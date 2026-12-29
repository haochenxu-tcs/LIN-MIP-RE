import LinearTest.HilbertSchmidt
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quantitative marker test (2.3)
Explicit determinant-one matrices, with a bound in terms of the error of
their multiplication table, the negative pin and the lift of the diagonal.
-/
namespace LinearTest.Signal
open Matrix HS
open scoped Matrix MatrixGroups
noncomputable section
section Table
variable (R : Type*) [CommRing R]

def upper : SL(2,R) := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
def lower : SL(2,R) := ⟨!![1, 0; -1, 1], by simp [det_fin_two]⟩
def quarter : SL(2,R) := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩
def center : SL(2,R) := ⟨!![-1, 0; 0, -1], by simp [det_fin_two]⟩

theorem quarter_word : upper R * lower R * upper R = quarter R := by
  apply SpecialLinearGroup.ext
  intro i j
  change ((upper R).val * (lower R).val * (upper R).val) i j = (quarter R).val i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, quarter, Matrix.mul_apply, Fin.sum_univ_two]

theorem interchange : lower R * quarter R = quarter R * upper R := by
  apply SpecialLinearGroup.ext
  intro i j
  change ((lower R).val * (quarter R).val) i j = ((quarter R).val * (upper R).val) i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, quarter, Matrix.mul_apply, Fin.sum_univ_two]

theorem quarter_sq : quarter R * quarter R = center R := by
  apply SpecialLinearGroup.ext
  intro i j
  change ((quarter R).val * (quarter R).val) i j = (center R).val i j
  fin_cases i <;> fin_cases j <;>
    simp [center, quarter, Matrix.mul_apply, Fin.sum_univ_two]

variable {G : Type*} [Group G] {d : G → G → ℝ} (hd : BiInvariant d)
include hd

private theorem subadd (x y : G) : d (x * y) 1 ≤ d x 1 + d y 1 := by
  simpa only [one_mul] using hd.mul x y 1 1

/-- No exact representation is assumed. The nine units of table slack
come from multiplying three letters twice, two interchanges and the square. -/
theorem six_bound (ρ : SL(2,R) → G) {ε : ℝ}
    (hm : ∀ a b, d (ρ a * ρ b) (ρ (a * b)) ≤ ε) :
    d (ρ (center R)) 1 ≤ 6 * d (ρ (upper R)) 1 + 9 * ε := by
  let c := upper R
  let b := lower R
  let r := quarter R
  have h₁ : d (ρ b) 1 ≤ d (ρ c) 1 + 2 * ε := by
    have h : d (ρ b * ρ r) (ρ r * ρ c) ≤ ε + ε := by
      refine (hd.triangle _ (ρ (b * r)) _).trans (add_le_add (hm b r) ?_)
      rw [show b * r = r * c from interchange R, hd.symm]
      exact hm _ _
    have t := hd.triangle (ρ b * ρ r) (ρ r * ρ c) (ρ r)
    have hbr : d (ρ b * ρ r) (ρ r) = d (ρ b) 1 := by simpa using hd.right (ρ r) (ρ b) 1
    have hrc : d (ρ r * ρ c) (ρ r) = d (ρ c) 1 := by simpa using hd.left (ρ r) (ρ c) 1
    rw [hbr, hrc] at t
    linarith only [h, t]
  have h₂ (a a' : SL(2,R)) :
      d (ρ (a * a')) 1 ≤ ε + (d (ρ a) 1 + d (ρ a') 1) := by
    refine (hd.triangle _ (ρ a * ρ a') _).trans (add_le_add ?_ (subadd hd _ _))
    rw [hd.symm]
    exact hm _ _
  have ht := h₂ (c * b) c
  rw [show c * b * c = r from quarter_word R] at ht
  have hj := h₂ r r
  rw [show r * r = center R from quarter_sq R] at hj
  change _ ≤ 6 * d (ρ c) 1 + 9 * ε
  linarith only [h₁, ht, hj, h₂ c b]

end Table

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

def negId : unitaryGroup n ℂ :=
  ⟨-1, by constructor <;> simp⟩

theorem negative : dist₂ (negId (n := n)) 1 = 2 := by
  have h : dist₂ (negId (n := n)) 1 ^ 2 = 4 := by
    rw [normalized]
    change (((-1 : Matrix n n ℂ) - 1)ᴴ * ((-1 : Matrix n n ℂ) - 1)).trace.re / _ = _
    rw [conjTranspose_sub, conjTranspose_neg, conjTranspose_one, sub_mul, mul_sub,
      neg_mul, neg_mul]
    simp [trace_sub, trace_neg, trace_one]
    field_simp
    ring
  nlinarith [invariant.nonneg (negId (n := n)) 1]

theorem pinned (R : Type*) [CommRing R] (ρ : SL(2,R) → unitaryGroup n ℂ) {ε : ℝ}
    (hm : ∀ a b, dist₂ (ρ a * ρ b) (ρ (a * b)) ≤ ε) :
    2 ≤ 6 * dist₂ (ρ (upper R)) 1 + 9 * ε + dist₂ negId (ρ (center R)) := by
  have h := invariant.triangle (negId (n := n)) (ρ (center R)) 1
  rw [negative] at h
  linarith only [h, six_bound R invariant ρ hm]

omit [Nonempty n] in
/-- The support is counted with spectral multiplicity. -/
theorem support (D : unitaryGroup n ℂ) (z : n → ℂ) (hD : D.val = diagonal z)
    (hz : ∀ i, ‖z i‖ = 1) :
    dist₂ D 1 ^ 2 ≤ 4 * ((Finset.univ.filter fun i => z i ≠ 1).card : ℝ) / Fintype.card n := by
  classical
  have hu : (1 : unitaryGroup n ℂ).val = diagonal (fun _ => 1) := rfl
  unfold dist₂
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_entries, hD, hu, diagonal_sub]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i, if z i ≠ 1 then (4 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [diagonal_apply_eq]
        by_cases h : z i = 1
        · simp [h]
        · rw [if_pos h]
          have e := norm_sub_le (z i) 1
          rw [hz i, norm_one] at e
          nlinarith [norm_nonneg (z i - 1)]
      · intro j _ h
        simp [diagonal_apply_ne _ h.symm]
      · simp
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem quantitative_mass (R : Type*) [CommRing R] (ρ : SL(2,R) → unitaryGroup n ℂ)
    {ε : ℝ} (hm : ∀ a b, dist₂ (ρ a * ρ b) (ρ (a * b)) ≤ ε)
    (D : unitaryGroup n ℂ) (z : n → ℂ) (hD : D.val = diagonal z) (hz : ∀ i, ‖z i‖ = 1) :
    let e := 9 * ε + dist₂ negId (ρ (center R)) + 6 * dist₂ (ρ (upper R)) D
    (max 0 (2 - e))^2 / 144 ≤
      ((Finset.univ.filter fun i => z i ≠ 1).card : ℝ) / Fintype.card n := by
  intro e
  have hp := pinned R ρ hm
  have ht := invariant.triangle (ρ (upper R)) D 1
  have h : max 0 (2-e) ≤ 6 * dist₂ D 1 := by
    apply max_le
    · exact mul_nonneg (by norm_num) (invariant.nonneg _ _)
    · unfold e
      linarith only [hp, ht]
  have h₂ := pow_le_pow_left₀ (le_max_left _ _) h 2
  have h₃ := support D z hD hz
  rw [mul_div_assoc] at h₃
  linarith only [h₂, h₃]

end Matrices
end
end LinearTest.Signal
