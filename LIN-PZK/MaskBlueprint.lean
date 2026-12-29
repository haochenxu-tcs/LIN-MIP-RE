import InputPlan
import ExplicitMarginal

/-!
## A fixed instruction table for the arithmetic masks

The table is independent of the input, position, digit and group. Its
index consists of a branch, one carry bit and a fixed-length answer
pattern. In particular the entire circuit decision predicate has been
evaluated *before* a row is selected. The remaining parameters are
addresses substituted for the finitely many symbols of type `Slot`.
-/
noncomputable section
namespace PZK.Input.Index.MaskRuntime
open LinearTest ChartsRecovery Table8 Parity Finset
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option Elab.async false

inductive Slot
  | one | position | input (i : Fin 19) | first | second | total
deriving DecidableEq, Fintype

def token (t : template.Token) : Key × Slot :=
  match tokenPort t with
  | none => (.inr t,.position)
  | some none => (.inl 0,.one)
  | some (some i) =>
    if i.val = 0 then (.inl 1,.one) else
    if i.val = 1 then (.inl 2,.one) else (.inl 3,.input i)

def form (b : Kind16) (k : Fin 2) : MixedTape.Signature (Key × Slot) Bin :=
  match b with
  | none => MixedTape.signature (template.queries (fun _ => Carry.probeStyle)
      (fun _ : Unit => token)) ()
  | some i => ⟨4,![(.inl 3,.first),
      (if i = none then (.inl 0,.one) else (.inl 3,.second)),
      (.inl 3,.total),(.inl 2,.one)],fun _ => 0,
      fun y => Carry.carryTest (y 0).1 (y 1).1 (y 2).1 (y 3).1 k.val = true⟩

variable (w : Instance)

def source (x : Pos w) : Kind16 → Digit w
  | none => 0
  | some none => 1
  | some (some none) => AddressDigits.digit x 0
  | some (some (some b)) => letter w.E x (out b)

def value (b : Kind16) (x : Pos w) (a : Digit w) : Slot → Group w
  | .one => 1
  | .position => place w x
  | .input i => (dig w (actual w.E x i : ℕ)).2
  | .first => (dig w a).2
  | .second => (dig w (source w x b)).2
  | .total => (dig w (a + source w x b)).2

theorem token_eq (b : Kind16) (x : Pos w) (a : Digit w) (t : template.Token) :
    Prod.map id (value w b x a) (token t) = address w x t := by
  rw [← tokenAddress_eq]
  unfold token tokenAddress
  rcases h : tokenPort t with _|(_|i)
  · rfl
  · rfl
  · simp only [port]
    by_cases h₁ : i.val = 0
    · rw [if_pos h₁,dif_pos h₁]
      rfl
    rw [if_neg h₁,dif_neg h₁]
    by_cases h₂ : i.val = 1
    · rw [if_pos h₂,dif_pos h₂]
      rfl
    rw [if_neg h₂,dif_neg h₂]
    by_cases h₃ : i.val < 10
    · rw [dif_pos h₃]
      let j : Fin 8 := ⟨i.val-2,by omega⟩
      change dig w (actual w.E x i : ℕ) = dig w (AddressDigits.digit x j)
      have he : i = pos j := Fin.ext (by simp only [pos,j]; omega)
      rw [he,actual_pos,ZMod.natCast_zmod_val]
    · rw [dif_neg h₃]
      let j : Fin 9 := ⟨i.val-10,by omega⟩
      change dig w (actual w.E x i : ℕ) = dig w (letter w.E x j)
      have he : i = sym j := Fin.ext (by simp only [sym,j]; omega)
      rw [he,actual_sym,ZMod.natCast_zmod_val]

def carryBit (a c : Digit w) : Fin 2 := ⟨Carry.carry a c,Nat.lt_succ_of_le (Carry.carry_le_one _ _)⟩

private theorem sig_eq {J : Type} (ar : ℕ) (f g : Fin ar → J)
    (off : Fin ar → Fin 8 → ℤ) (accept : (Fin ar → Bin) → Prop) (h : ∀ i, f i = g i) :
    MixedTape.Signature.mk ar f off accept = MixedTape.Signature.mk ar g off accept := by
  rw [funext h]

theorem signature_eq (b : Kind16) (x : Pos w) (a : Digit w) :
    MixedTape.rename (Prod.map id (value w b x a))
        (form b (carryBit w a (source w x b))) =
      MixedTape.signature (mixture w) (b,x,a) := by
  rcases b with _|(_|(_|b))
  · apply sig_eq
    intro i
    exact token_eq w none x a _
  · have hk : (carryBit w a (source w x (some none))).val = (a.val+1)/w.L := by
      change (a.val+(1 : ZMod w.L).val)/w.L = _
      rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt w.large]
    dsimp only [form,MixedTape.rename]
    rw [hk]
    apply sig_eq
    intro i
    fin_cases i <;> rfl
  · apply sig_eq
    intro i
    fin_cases i <;> rfl
  · apply sig_eq
    intro i
    fin_cases i <;> rfl

/-- A row contains only finite data. In particular no predicate is
an argument of the interpolation routine. -/
structure Row (A : Type) where
  ar : ℕ
  words : Fin ar → Test.W (Draw.Ground 8)
  key : Fin ar → IndexedTape.Key Key
  slot : Fin ar → A
  bits : Bits ar
  pass : Bool

abbrev Pattern := Bits (width * 101)
abbrev Index := Kind16 × Fin 2 × Pattern

def compile {A : Type} (s : MixedTape.Signature (Key × A) Bin) (y : Pattern) : Row A :=
  let e := ChartsRecovery.index s.ar 101
  let bits : Bits (s.ar * 101) :=
    if h : s.ar * 101 ≤ width * 101 then IndexedTape.Plan.trim h y else fun _ => false
  ⟨s.ar*101,fun i => Draw.translate (s.off (e.symm i).1),
    fun i => ((s.name (e.symm i).1).1,(e.symm i).2),
    fun i => (s.name (e.symm i).1).2,bits,
    decide (s.accept (fun j => dec (fun t => bits (e (j,t)))))⟩

def build (i : Index) : Row Slot := compile (form i.1 i.2.1) i.2.2

/-- This list is independent of all external data. The same list works
for every recursively enumerable language. -/
def table : List (Index × Row Slot) :=
  (univ : Finset Index).toList.map (fun i => (i,build i))

def lookup (i : Index) : Row Slot :=
  ((table.find? (fun r => decide (r.1 = i))).map Prod.snd).getD
    ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,true⟩

theorem lookup_eq (i : Index) : lookup i = build i := by
  unfold lookup
  cases h : table.find? (fun r => decide (r.1 = i)) with
  | none =>
    have hm : (i, build i) ∈ table := List.mem_map.mpr ⟨i,by simp,rfl⟩
    exact False.elim (List.find?_eq_none.mp h _ hm (decide_eq_true rfl))
  | some r =>
    have hm : r ∈ table := List.mem_of_find?_eq_some h
    have he : r.1 = i := of_decide_eq_true
      (List.find?_some (l:=table) (a:=r) (p:=fun q => decide (q.1 = i)) h)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    change j = i at he
    subst j
    rfl

def emit {A : Type} (H : Type) (_p : ℕ) (r : Row A) (f : A → Group w) :
    Test (IndexedTape.Letter Key (Group w) H) :=
  if r.pass then .raw [] else .mask (BitGame.portsOf H (fun i =>
    (Test.rename Sum.inl (r.words i) ++ [(Sum.inr (f (r.slot i)),true)],r.key i)) r.bits)

theorem compile_map {A : Type} (H : Type) (p : ℕ)
    (s : MixedTape.Signature (Key × A) Bin) (y : Pattern) (f : A → Group w) :
    emit w H p (compile s y) f =
      emit w H p (compile (MixedTape.rename (Prod.map id f) s) y) id := rfl

theorem compile_plan (H : Type) (p : ℕ) (x : (mixture w).Ω) (y : Pattern) :
    emit w H p (compile (MixedTape.signature (mixture w) x) y) id =
      (plan w).tests H p (x,y) := by
  have h : (mixture w).ar x * 101 ≤ width * 101 := ((plan w).limited x).1
  simp only [compile,MixedTape.signature,dif_pos h]
  rfl

theorem emit_eq (H : Type) (p : ℕ) (b : Kind16) (x : Pos w) (a : Digit w) (y : Pattern) :
    emit w H p (lookup (b,carryBit w a (source w x b),y)) (value w b x a) =
      (plan w).tests H p ((b,x,a),y) := by
  rw [lookup_eq]
  dsimp only [build]
  rw [compile_map,signature_eq,compile_plan]

end PZK.Input.Index.MaskRuntime
