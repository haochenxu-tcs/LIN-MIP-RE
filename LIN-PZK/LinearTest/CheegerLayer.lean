import LinearTest.Schmidt
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# The finite layer estimate in the symmetric Cheeger inequality (P L.1)

Use exact finite quadrature on squared values. A weighted square
inequality at each ordered pair of indices implements the optimized
Cauchy–Schwarz step without dividing by the norm of the vector.
-/

noncomputable section
namespace LinearTest.Cheeger
open Finset Schmidt

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ι → ℝ} {b : ℝ}

private theorem crossing (hsym : ∀ i j, M i j = M j i) (S : Finset ι) :
    (∑ i, ∑ j, M i j * ((if i ∈ S then (1:ℝ) else 0) -
      (if j ∈ S then 1 else 0)) ^ 2) = 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j := by
  let F := fun i j => if i ∈ S then (if j ∈ Sᶜ then M i j else 0) else 0
  have hf (i : ι) : ∑ j, F i j = if i ∈ S then ∑ j ∈ Sᶜ, M i j else 0 := by
    by_cases hi : i ∈ S
    · simp only [F, if_pos hi, sum_ite_mem, univ_inter]
    · simp [F, hi]
  have hsum : ∑ i, ∑ j, F i j = ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j := by
    simp only [hf, sum_ite_mem, univ_inter]
  calc
    _ = ∑ i, ∑ j, (F i j + F j i) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [F, hi, hj, hsym i j]
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => F j i), hsum, two_mul]

/-- The lower bound on cuts integrates to twice the isoperimetric
constant times the squared norm. -/
theorem coarea (hsym : ∀ i j, M i j = M j i)
    (hcut : ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
      b * S.card ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : 2 * (univ.filter fun i => 0 < f i).card ≤ Fintype.card ι) :
    2 * b * (∑ i, f i ^ 2) ≤ ∑ i, ∑ j, M i j * |f i ^ 2 - f j ^ 2| := by
  have hp : ∀ x ∈ spectrum f, 0 ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact sq_nonneg _
  obtain ⟨w,hw,he⟩ := spectrum_weights (spectrum f) hp
  have hv : (∑ t ∈ spectrum f, w t * cutRank f t) = ∑ i, f i ^ 2 := by
    simp only [cutRank, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => he _ (spectrum_mem f i)
  let A (t : ℝ) := ∑ i, ∑ j, M i j * (bit t (f i ^ 2) - bit t (f j ^ 2)) ^ 2
  have ha : (∑ t ∈ spectrum f, w t * A t) =
      ∑ i, ∑ j, M i j * |f i ^ 2 - f j ^ 2| := by
    simp only [A, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← cut_difference he (spectrum_mem f i) (spectrum_mem f j), mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [← hv, ← ha, mul_sum]
  refine sum_le_sum fun t ht => ?_
  by_cases hz : w t = 0
  · simp [hz]
  have hwt : 0 < t := lt_of_lt_of_le (lt_of_le_of_ne (hw t ht).1 (Ne.symm hz)) (hw t ht).2
  let S := univ.filter fun i => t ≤ f i ^ 2
  have hS : S ⊆ univ.filter fun i => 0 < f i := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hit : t ≤ f i ^ 2 := (mem_filter.mp hi).2
    exact lt_of_le_of_ne (hf i) (fun h => by rw [← h] at hit; nlinarith)
  have hcard := (Nat.mul_le_mul_left 2 (Finset.card_le_card hS)).trans hs
  have hA : A t = 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j := by
    simpa only [A, S, mem_filter, mem_univ, true_and, bit] using crossing hsym S
  have hr : cutRank f t = (S.card : ℝ) := sum_boole _ _
  rw [hA, hr, mul_left_comm (2 * b), mul_assoc 2 b]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hcut S hcard) (by norm_num)) (hw t ht).1

private theorem young (b x y : ℝ) :
    b * |x ^ 2 - y ^ 2| ≤ (x-y)^2 + (b^2/2) * (x^2 + y^2) := by
  rw [sq_sub_sq, abs_mul]
  nlinarith only [sq_nonneg (|x-y| - b / 2 * |x+y|),
    mul_nonneg (sq_nonneg b) (sq_nonneg (x-y)), sq_abs (x-y),
    congrArg (fun u : ℝ => b ^ 2 * u) (sq_abs (x+y))]

omit [DecidableEq ι] in
theorem marginals (hsym : ∀ i j, M i j = M j i) (hrow : ∀ i, ∑ j, M i j = 1)
    (g : ι → ℝ) :
    (∑ i, ∑ j, M i j * (g i + g j)) = 2 * ∑ i, g i := by
  have hcol (i : ι) : ∑ j, M j i = 1 := by
    rw [← hrow i]
    exact sum_congr rfl fun j _ => hsym j i
  simp only [mul_add, sum_add_distrib]
  rw [sum_comm (f := fun i j => M i j * g j)]
  simp only [← sum_mul, hrow, hcol, one_mul, two_mul]

/-- The small-support estimate in unnormalized units. -/
theorem small_support (hb : 0 < b) (hpos : ∀ i j, 0 ≤ M i j)
    (hsym : ∀ i j, M i j = M j i) (hrow : ∀ i, ∑ j, M i j = 1)
    (hcut : ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
      b * S.card ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : 2 * (univ.filter fun i => 0 < f i).card ≤ Fintype.card ι) :
    b ^ 2 * (∑ i, f i ^ 2) ≤ ∑ i, ∑ j, M i j * (f i - f j)^2 := by
  have hk : b * (2 * b * ∑ i, f i ^ 2) ≤
      (∑ i, ∑ j, M i j * (f i - f j)^2) +
        (b ^ 2 / 2) * (∑ i, ∑ j, M i j * (f i ^ 2 + f j ^ 2)) := by
    refine (mul_le_mul_of_nonneg_left (coarea hsym hcut f hf hs) hb.le).trans ?_
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_left_comm b, mul_left_comm (b ^ 2 / 2), ← mul_add]
    exact mul_le_mul_of_nonneg_left (young b (f i) (f j)) (hpos i j)
  rw [marginals hsym hrow (fun i => f i ^ 2)] at hk
  linarith only [hk]

end LinearTest.Cheeger
