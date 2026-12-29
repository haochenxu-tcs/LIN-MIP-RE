import LinearTest.Operator
import LinearTest.RowGame
import LinearTest.Parity
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases

/-!
# Attained completeness for the parity row compiler

The padding variable is represented by the identity. The pin, when
present, is represented by minus the identity. A single assignment is
used across all random tapes and repeated occurrences of each label.
-/
noncomputable section
namespace LinearTest.RowGame

open Matrix Parity
open scoped Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

private def rep : unitaryGroup n ℂ →*
    Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ where
  toFun u := reindexAlgEquiv ℂ ℂ (Fintype.equivFin n) u.val
  map_one' := map_one (reindexAlgEquiv ℂ ℂ (Fintype.equivFin n))
  map_mul' u v := map_mul (reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)) u.val v.val

private theorem rep_reflection (u : unitaryGroup n ℂ) (hu : u * u = 1) :
    Measurement.Reflection (rep u) := by
  have hh : u.valᴴ * u.val = 1 := u.property.1
  have hs : u.val * u.val = 1 := congrArg Subtype.val hu
  have hm : u.valᴴ = u.val := by
    calc
      _ = u.valᴴ * (u.val * u.val) := by rw [hs, Matrix.mul_one]
      _ = u.val := by rw [← Matrix.mul_assoc, hh, Matrix.one_mul]
  exact ⟨congrArg (reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)) hm,
    by rw [← map_mul, hu, map_one]⟩

private def Equation {k : ℕ} (A : Fin k → Matrix n n ℂ) (b : Bool) : Prop :=
  (∀ i j, A i * A j = A j * A i) ∧ Measurement.product A = Measurement.signed b 1

private theorem singleton (a : Matrix n n ℂ) (b : Bool) (ha : a = Measurement.signed b 1) :
    Equation (fun _ : Fin 1 => a) b := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rw [Measurement.product, Measurement.product, Matrix.mul_one, ha]

private theorem padded {G : Type*} [Group G] (μ : G →* Matrix n n ℂ)
    {x y z : G} (r : Gadgets.Row x y z) :
    Equation ![μ x, μ y, μ z, 1] false := by
  obtain ⟨hxy, hxz, hyz⟩ := r.commute_all
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [← map_mul, hxy, hxz, hyz]
  · simp [Measurement.product, Measurement.signed, ← map_mul, ← mul_assoc, r.prod]

variable {V : Type} [Fintype V] {t : ℕ}

/-- Convert exact triple relations into a perfect strategy on all rows of
the compiled game. The dimension is the cardinality of the original
unitary index set. Neither full support nor uniform row sampling is needed. -/
theorem attained_of_rows (b : ℕ) (l : Bits t → List (Triple V)) (j : Option V) (good : Good l)
    (hn : 0 < Fintype.card n) (R : V → unitaryGroup n ℂ)
    (hi : ∀ v, R v * R v = 1)
    (hr : ∀ z, ∀ r ∈ l z, Gadgets.Row (R r.1) (R r.2.1) (R r.2.2))
    (hj : ∀ y, j = some y → (R y).val = -1) :
    Game.attained (game b l j good) := by
  let U (w : Option V) : unitaryGroup n ℂ := w.elim 1 R
  let A (i : Fin (Fintype.card (Option V))) := rep (U ((idx V).symm i))
  have hA (v : Option V) : A (idx V v) = rep (U v) := by simp [A]
  have hzero : A (idx V none) = 1 := by
    rw [hA]
    exact map_one rep
  have hsome (v : V) : A (idx V (some v)) = rep (R v) := hA _
  have href (i) : Measurement.Reflection (A i) := by
    apply rep_reflection
    cases (idx V).symm i with
    | none => exact one_mul _
    | some v => exact hi v
  let P (k : ℕ) (p : Fin k → Fin (Fintype.card (Option V))) (e : Bool) :=
    Equation (fun i => A (p i)) e
  have he : ∀ r, P _ ((game b l j good).port r) ((game b l j good).rhs r) := by
    apply (all_iff b l j good P).mpr
    refine ⟨?_, singleton _ false hzero, singleton _ _ ?_⟩
    · intro z r h
      have hp : (fun i => A (ports r i)) = ![rep (R r.1), rep (R r.2.1), rep (R r.2.2), 1] := by
        funext i
        fin_cases i <;> simp [ports, hsome, hzero]
      unfold P
      rw [hp]
      exact padded rep (hr z r h)
    · cases j with
      | none => exact hzero
      | some v =>
        rw [hsome]
        change reindexAlgEquiv ℂ ℂ (Fintype.equivFin n) (R v).val = -1
        rw [hj v rfl, map_neg, map_one]
  haveI : NeZero (Fintype.card n) := ⟨hn.ne'⟩
  exact Game.operator_attained (G := game b l j good) (d := Fintype.card n)
    ⟨A, href, fun r => (he r).1, fun r => (he r).2⟩

/-- Involutivity on unused variables is unnecessary. The triples and
negative pin already guarantee it at every label they mention. -/
theorem attained_of_triples (b : ℕ) (l : Bits t → List (Triple V)) (j : Option V) (good : Good l)
    (hn : 0 < Fintype.card n) (R : V → unitaryGroup n ℂ)
    (hr : ∀ z, ∀ r ∈ l z, Gadgets.Row (R r.1) (R r.2.1) (R r.2.2))
    (hj : ∀ y, j = some y → (R y).val = -1) :
    Game.attained (game b l j good) := by
  classical
  let S (v : V) := if R v * R v = 1 then R v else 1
  have he (v : V) (hv : R v * R v = 1) : S v = R v := if_pos hv
  refine attained_of_rows b l j good hn S ?_ ?_ ?_
  · intro v
    by_cases hv : R v * R v = 1
    · rw [he v hv, hv]
    · simp [S, hv]
  · intro z r h
    have h₁ := hr z r h
    rw [he _ h₁.x2, he _ h₁.y2, he _ h₁.z2]
    exact h₁
  · intro y hy
    have hs : R y * R y = 1 := by
      apply Subtype.ext
      change (R y).val * (R y).val = 1
      rw [hj y hy, neg_mul_neg, one_mul]
    rw [he y hs, hj y hy]

end LinearTest.RowGame
