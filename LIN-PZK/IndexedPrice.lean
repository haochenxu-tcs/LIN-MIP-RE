import IndexedAssemble

/-!
# Cost of assembling, counting and selecting a test

The only input-dependent equality on letters is the comparison of the
nine residue entries of an external group element. The bit names and
auxiliary symbols come from fixed finite sets.
-/

namespace PZK.Input.Index.Parameters
open LinearTest LinearTest.Parity LinearTest.Hon.Generate
  Transducer Dummy Multiply SparseOp Binary
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span concrete directionMap

def groupEq (m : ℕ) : DecidableEq (Draw.GroupAt m) := fun a b =>
  if h : ∀ i j, (a.val i j).val = (b.val i j).val then
    isTrue (Subtype.ext (funext fun i => funext fun j => ZMod.val_injective _ (h i j)))
  else isFalse (fun he => h (by subst b; exact fun _ _ => rfl))

noncomputable section
local instance : Fintype template.Token := template.finite_token
open scoped Classical
variable (P : Parameters) (u : Instance)

def letterEq : DecidableEq (P.Letter u) := by
  letI : DecidableEq (Group u) := groupEq (Address.level u.m+1)
  letI : DecidableEq Key := Classical.typeDecidableEq Key
  letI : DecidableEq P.alphabet := Classical.typeDecidableEq P.alphabet
  unfold Letter IndexedTape.Letter IndexedTape.Motion IndexedTape.Key BitGame.Name
  infer_instance

abbrev SourceRoutine := Bits (P.fixed.suite.t u) → Test (P.Letter u) × ℕ

def count (r : P.SourceRoutine u) :=
  @TestRun.prepare _ _ (P.letterEq u) r (P.charge u)

def pick (r : P.SourceRoutine u) (z : Bits (P.fixed.compressed u)) :=
  @TestRun.choose _ _ (P.letterEq u) r (P.charge u) (List.ofFn z)

theorem count_eq (r : P.SourceRoutine u) (h : ∀ z, (r z).1 = P.fixed.tests u z) :
    (P.count u r).1 = P.fixed.compressed u :=
  @TestRun.prepare_eq _ _ (P.letterEq u) r (P.charge u) (P.fixed.tests u) h

theorem pick_eq (r : P.SourceRoutine u) (h : ∀ z, (r z).1 = P.fixed.tests u z)
    (z : Bits (P.fixed.compressed u)) :
    (P.pick u r z).1 = TestResample.compact (P.fixed.tests u) z :=
  @TestRun.choose_eq _ _ (P.letterEq u) r (P.charge u) (P.fixed.tests u) h z

theorem charged (r : P.SourceRoutine u) (h : ∀ z, (r z).1 = P.fixed.tests u z)
    (z : Bits (P.fixed.compressed u)) :
    TestRun.size (P.nameCharge u) (TestRun.encode (P.pick u r z).1) ≤ P.charge u := by
  rw [P.pick_eq u r h]
  obtain ⟨y,hy⟩ := TestResample.member (P.fixed.tests u) z
  rw [hy]
  exact P.test_size u y

theorem cost_bound (c : Nat.Partrec.Code) (r : ∀ u, P.SourceRoutine u)
    (h : ∀ u z, (r u z).1 = P.fixed.tests u z)
    (q : Instance → ℕ) (hq : ∀ u z, (r u z).2 ≤ q u)
    (hb : Bounded (fun x => q (instanceOfCode c x))) :
    ∃ a d : ℕ, ∀ x z,
      (P.count (instanceOfCode c x) (r (instanceOfCode c x))).2 +
      (P.pick (instanceOfCode c x) (r (instanceOfCode c x)) z).2 ≤ a * (x.length+1)^d := by
  obtain ⟨a,d,ha⟩ := (TestRun.budget_bounded (Budget.tape_bound P.fixed c)
    (P.charge_bounded c) hb).scale 2
  refine ⟨a,d,fun x z => ?_⟩
  let v := instanceOfCode c x
  exact (@TestRun.both_le _ _ (P.letterEq v) (r v) (P.charge v) (q v) (hq v) (List.ofFn z)
    (List.length_ofFn.trans (P.count_eq v (r v) (h v)).symm)).trans (ha x)

end
end PZK.Input.Index.Parameters
