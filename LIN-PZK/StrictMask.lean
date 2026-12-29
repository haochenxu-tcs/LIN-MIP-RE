import StrictAddress
import PTView

/-! Computing the projected masks. The fixed table is indexed only by finite data.
Its inputs, including the actual address planes and carry, are computed below. -/

noncomputable section
namespace Strict.PT
open Fast (Env Small SameArg inp view view_incl view_ext view_alphabet)
open LinearTest LinearTest.Parity PZK PZK.Input PZK.Input.Index MaskRuntime
attribute [local instance] LinearTest.Time.Encode.finite_box
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option Elab.async false

theorem asFin {e : Env} {n : ℕ} {f : e.X → Fin (n+1)}
    (h : PT e (fun x => (f x).val)) : PT e f := by
  let code : Fin (n+1) → Fin (n+1) → Bool := fun a b => decide (a.val = b.val)
  have hinj : Function.Injective code := by
    intro a b he
    apply Fin.ext
    have ht := congrFun he b
    simpa [code] using ht
  have t : PT e (fun x => code (f x)) :=
    .tuple fun i => h.eq (.const i.val)
  exact (t.table (Function.invFun code)).congr fun _ => Function.leftInverse_invFun hinj _

theorem byKey {e : Env} {A I : Type} [Finite I] [Code I] [Code A] {b : e.X → I}
    (hb : PT e b) {f : e.X → I → A} (body : ∀ i, PT e (fun x => f x i)) :
    PT e (fun x => f x (b x)) :=
  hb.casesOnKey fun i => ((body i).cut _).congr fun y => congrArg (f y.1) y.2.symm

theorem bitsNum {e : Env} {n : e.X → ℕ} {z : ∀ x, Bits (n x)}
    (hz : PT e (fun x => List.ofFn (z x))) :
    PT e (fun x => (Flat.bitsEquiv _ (z x)).val) := by
  apply hz.binary.congr
  intro x
  change (TestResample.index _ (z x)).val = _
  apply congrArg Fin.val
  apply (TestResample.index _).symm.injective
  rw [Equiv.symm_apply_apply]
  exact funext fun i => (Flat.bitsEquiv_apply (z x) i).symm

def projected (H : Type) (r : Row Slot) (g : Slot → Time.Cell) :
    Test (Block.Symbols H) :=
  if r.pass then .raw [] else .mask (List.ofFn fun i =>
    let m : Test.W (Block.Symbols H) :=
      (r.words i).map (fun z => (.inl (some (.inl z.1)),z.2)) ++ [(.inr (g (r.slot i)),true)]
    (m ++ [(.inl (some (.inr (.inl (r.key i)))),true)] ++ Test.inv m,r.bits i))

theorem projected_eq (H : Type) (p : ℕ) (w : Instance) (k : ℕ)
    (r : Row Slot) (f : Slot → PZK.Input.Index.Group w) :
    projected H r (fun s => Time.plane (f s).val k) =
      Time.Encode.translate (view w k) (emit w H p r f) := by
  unfold projected emit
  split
  · rfl
  simp only [BitGame.portsOf,BitGame.up,BitGame.port,BitGame.moves,Test.rename,Test.inv,
    Time.Encode.translate,Time.Encode.word,Time.Encode.entry,Time.Encode.annotate,
    List.map_ofFn,List.map_append,List.map_reverse,List.map_map,List.map_cons,List.map_nil,
    Function.comp_def]
  rfl

variable (e : Env) (c : Nat.Partrec.Code)
    {i : ∀ x, Pos (inp e c x)} {a : ∀ x, Digit (inp e c x)}

theorem operandReg (hi : PT e (fun x => (i x).val)) (b : Kind16) :
    Reg e (m := fun x => (inp e c x).L) (fun x => source (inp e c x) (i x) b) := by
  rcases b with _ | (_ | (_ | b))
  · exact Reg.zero _ _
  · exact Reg.one (side e c)
  · exact lowCoord e c (i := i) hi
  · unfold Reg
    exact (coordinate e c (i := i) hi (Input.sym (out b))).congr fun x => by
      rw [Input.actual_sym,ZMod.natCast_zmod_val]; rfl

theorem valueReg (hi : PT e (fun x => (i x).val)) (ha : PT e (fun x => (a x).val))
    (b : Kind16) (s : Slot) (u v : Fin 3) :
    PT e (fun x => ((value (inp e c x) b (i x) (a x) s).val u v).val) := by
  have h := operandReg e c (i := i) hi b
  cases s with
  | one => exact identity e c u v
  | position => exact placement e c (j := i) hi u v
  | input t => exact instruction e c (i := i) hi (.coordinate t) u v
  | first => exact placeDigit e c (d := a) ha u v
  | second =>
    exact placeDigit e c (d := fun x => source (inp e c x) (i x) b) h u v
  | total =>
    have ha' : Reg e (m := fun x => (inp e c x).L) a := ha
    exact placeDigit e c (d := fun x => a x + source (inp e c x) (i x) b)
      (ha'.add h (side e c)) u v

theorem drawLen : PT e (fun x => random (inp e c x)) :=
  (PT.const 4).add ((PT.const 9).mul (level e c))

theorem drawLenSmall : Small e (fun x => random (inp e c x)) :=
  (Small.const 4).add ((Small.const 9).mul (Small.level e c))

theorem drawValue {z : ∀ x, MaskRuntime.Tape (inp e c x)}
    (hz : PT e (fun x => List.ofFn (z x))) :
    PT e (fun x => (Flat.bitsEquiv _ (MaskRuntime.split (inp e c x) (z x)).1).val) := by
  let n := fun x => random (inp e c x)
  refine bitsNum (n := n) (z := fun x => (MaskRuntime.split (inp e c x) (z x)).1) ?_
  refine PT.tabulate n (f := fun x => (MaskRuntime.split (inp e c x) (z x)).1)
    (drawLen e c) (drawLenSmall e c) ?_
  exact (hz.up n).ofFn (e := idx e n) (v := fun y => z y.1) (i := fun y => Fin.castAdd (width*101) y.2)
    (PT.index e n)

theorem drawPattern {z : ∀ x, MaskRuntime.Tape (inp e c x)}
    (hz : PT e (fun x => List.ofFn (z x))) :
    PT e (fun x => (MaskRuntime.split (inp e c x) (z x)).2) := by
  refine .tuple fun i => ?_
  exact hz.ofFn (v := z) (i := fun x => Fin.natAdd (random (inp e c x)) i)
    ((drawLen e c).add (.const i.val))

local instance maskToken : Fintype template.Token := template.finite_token
theorem mask (H : Type) [Fintype H] (p n L : ℕ) {k : e.X → ℕ} (hk : PT e k)
    {z : ∀ x, MaskRuntime.Tape (inp e c x)} (hz : PT e (fun x => List.ofFn (z x))) :
    PT e fun x => Time.Runtime.pack n L
      (Time.Encode.translate (view (inp e c x) (k x)) (masks (inp e c x) H p (z x))) := by
  let w := inp e c
  let tape := fun x => MaskRuntime.split (w x) (z x)
  let t := fun x => Flat.bitsEquiv _ (tape x).1
  let b := fun x => (lottery (w x) (t x)).1
  let i := fun x => (lottery (w x) (t x)).2.1
  let a := fun x => (lottery (w x) (t x)).2.2
  have ht : PT e (fun x => (t x).val) := drawValue e c (z := z) hz
  let r : e.X → Fin 16 := fun x => ⟨(t x).val % 16,Nat.mod_lt _ (by decide)⟩
  have hr : PT e r := asFin (n := 15) (f := r) (ht.mod (.const 16))
  have hb : PT e b :=
    (hr.table branchIndex).congr fun x => (lottery_fields (w x) (t x)).1.symm
  have hpow := (side e c).pow (.const 8) (.const 8)
  have hi : PT e (fun x => (i x).val) :=
    ((ht.div (.const 16)).mod hpow).congr fun x => (lottery_fields (w x) (t x)).2.1.symm
  have ha : PT e (fun x => (a x).val) :=
    ((ht.div (.const 16)).div hpow).congr fun x => (lottery_fields (w x) (t x)).2.2.symm
  let g := fun x B s => Time.plane (value (w x) B (i x) (a x) s).val (k x)
  have hg : PT e (fun x => g x (b x)) := by
    apply byKey hb (f := g)
    intro B
    exact .tuple fun s => .tuple fun u => .tuple fun v =>
      (valueReg e c (i := i) (a := a) hi ha B s u v).testBit hk
  let bit := fun x B => carryBit (w x) (a x) (source (w x) (i x) B)
  have hc : PT e (fun x => bit x (b x)) := by
    apply byKey hb (f := bit)
    intro B
    exact asFin (n := 1) (f := fun x => bit x B)
      ((ha.add (operandReg e c (i := i) hi B)).div (side e c))
  have hkey := hb.pair (hc.pair (drawPattern e c (z := z) hz))
  refine ((hkey.pair hg).table fun d => Time.Runtime.pack n L
    (projected H (build d.1) d.2)).congr ?_
  intro x
  have h := emit_eq (w x) H p (b x) (i x) (a x) (tape x).2
  rw [lookup_eq] at h
  have he : (plan (w x)).tests H p ((b x,i x,a x),(tape x).2) =
      masks (w x) H p (z x) := by
    change (plan (w x)).tests H p (lottery (w x) (t x),(tape x).2) =
      (plan (w x)).tests H p (coinTape (w x) (tape x).1,(tape x).2)
    rw [coinTape_eq]; rfl
  have hp := projected_eq H p (w x) (k x) (build (b x, bit x (b x),(tape x).2))
    (value (w x) (b x) (i x) (a x))
  exact congrArg (Time.Runtime.pack n L)
    (hp.trans (congrArg (Time.Encode.translate (view (w x) (k x))) (h.trans he)))

end Strict.PT
