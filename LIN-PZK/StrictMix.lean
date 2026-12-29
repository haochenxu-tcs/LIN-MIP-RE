import PTView
import StrictMask

/-! Splitting the fair tape of a mixed source. Every index is computed by the
same bounded terms for all inputs. -/
noncomputable section
namespace Strict.PT
open Fast (Env Small SameArg inp view view_incl view_ext view_alphabet)
open LinearTest LinearTest.Parity PZK PZK.Input PZK.Input.Index Multiply SparseOp
attribute [local instance] LinearTest.Time.Encode.finite_box
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option Elab.async false
local instance tokenF : Fintype template.Token := template.finite_token

theorem changeLetters {H : Type} (w : Instance) (k : ℕ)
    (t : Test (BitGame.Name (Draw.Ground 8) Dummy.J H)) :
    Time.Encode.translate (view w k) (Hon.send (Dummy.incl w) t) =
    Time.Encode.translate (Sum.inl : _ → Block.Symbols H) t := by
  cases t <;>
    simp only [Hon.send,Test.rename,Time.Encode.translate,Time.Encode.word,Time.Encode.entry,
      Time.Encode.annotate,List.map_map,Function.comp_def,view_incl] <;> rfl

theorem firstBranch (e : Env) (w : e.X → Instance) (k : e.X → ℕ) (n L : ℕ)
    {H : Type} [Fintype H] {d : ℕ} (f : Bits d → Test (BitGame.Name (Draw.Ground 8) Dummy.J H))
    {z : e.X → Bits d} (hz : PT e (fun x => List.ofFn (z x))) :
    PT e (fun x => Time.Runtime.pack n L
      (Time.Encode.translate (view (w x) (k x)) (Hon.send (Dummy.incl (w x)) (f (z x))))) := by
  have ht : PT e z := .tuple fun i => hz.ofFn (v := z) (i := fun _ => i) (.const i.val)
  exact (ht.table fun u => Time.Runtime.pack n L
    (Time.Encode.translate (Sum.inl : _ → Block.Symbols H) (f u))).congr fun _ =>
      congrArg _ (changeLetters _ _ _).symm

theorem mix (e : Env) {a b : e.X → ℕ} {I : e.X → Type} {A : Type} [Code A]
    (F : ∀ x, Test (I x) → A) (u : ∀ x, Bits (a x) → Test (I x))
    (v : ∀ x, Bits (b x) → Test (I x))
    (ha : PT e a) (sa : Small e a) (hb : PT e b) (sb : Small e b)
    (hu : ∀ z : ∀ x, Bits (a x), PT e (fun x => List.ofFn (z x)) →
      PT e (fun x => F x (u x (z x))))
    (hv : ∀ z : ∀ x, Bits (b x), PT e (fun x => List.ofFn (z x)) →
      PT e (fun x => F x (v x (z x))))
    (z : ∀ x, Bits (a x+b x+1)) (hz : PT e (fun x => List.ofFn (z x))) :
    PT e (fun x => F x (Draw.mix (u x) (v x) (z x))) := by
  let l := fun x (j : Fin (a x)) => z x (Fin.castAdd (b x) j).succ
  let r := fun x (j : Fin (b x)) => z x (Fin.natAdd (a x) j).succ
  have hl : PT e (fun x => List.ofFn (l x)) := by
    refine .tabulate a (f := l) ha sa ?_
    exact (hz.up a).ofFn (e := idx e a) (v := fun y => z y.1)
      (i := fun y => (Fin.castAdd (b y.1) y.2).succ) ((PT.index e a).add (.const 1))
  have hr : PT e (fun x => List.ofFn (r x)) := by
    refine .tabulate b (f := r) hb sb ?_
    exact (hz.up b).ofFn (e := idx e b) (v := fun y => z y.1)
      (i := fun y => (Fin.natAdd (a y.1) y.2).succ)
      (((ha.up b).add (PT.index e b)).add (.const 1))
  have h := hz.ofFn (v := z) (i := fun _ => 0) (.const 0)
  refine (h.select (hu l hl) (hv r hr)).congr ?_
  intro x
  change (if z x 0 then F x (u x (l x)) else F x (v x (r x))) =
    F x (if z x 0 then u x (l x) else v x (r x))
  split <;> rfl

variable (e : Env) (c : Nat.Partrec.Code)

theorem deckLen : PT e (fun x => Deck.extra Generator ListKey + depth (inp e c x)) :=
  (PT.const _).add ((PT.const 8).mul (level e c))

theorem deckSmall : Small e (fun x => Deck.extra Generator ListKey + depth (inp e c x)) :=
  (Small.const _).add ((Small.const 8).mul (Small.level e c))

theorem maskLen : PT e (fun x => random (inp e c x) + width*101) :=
  (drawLen e c).add (.const _)

theorem maskSmall : Small e (fun x => random (inp e c x) + width*101) :=
  (drawLenSmall e c).add (.const _)

theorem tape {H : Type} {p L s : ℕ} [Fact p.Prime] (B : Block H p L s) :
    PT e (fun x => B.suite.t (inp e c x)) :=
  ((PT.const s).add (((deckLen e c).add (maskLen e c)).add (.const 1))).add (.const 1)

theorem tapeCount {H : Type} {p L s : ℕ} [Fact p.Prime] (B : Block H p L s) :
    Small e (fun x => 2 ^ B.suite.t (inp e c x)) :=
  Small.of_word (Budget.tape_bound B c)

theorem coinList {n j : e.X → ℕ} (hn : PT e n) (sn : Small e n) (hj : PT e j) :
    PT e (fun x => List.ofFn (TapeRecord.coins (n x) (j x))) :=
  .tabulate n (f := fun x => TapeRecord.coins (n x) (j x)) hn sn
    ((hj.up n).testBit (PT.index e n))

end Strict.PT
