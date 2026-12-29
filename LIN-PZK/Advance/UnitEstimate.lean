import Advance.UnitCut
import Advance.UnitExpectation

/-! Assembling the rectangular estimates in normalized Frobenius distance.
There is no loss depending on the number of blocks. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {E : I → Matrix n n ℂ} {t : Finset I}
  {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δ : ℝ}
  {R : I → I → Prop} {W : I → I → Matrix n n ℂ}

omit [DecidableEq n] in
private theorem corner_factor (P Q B A : Matrix n n ℂ) :
    P * (B*A*B) * Q = (P*B)*A*(B*Q) := by
  simp only [Matrix.mul_assoc]

private theorem unit_global_norm {A B : Matrix n n ℂ}
    (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hs : ∑ i, E i=1)
    (hd : 0 ≤ δ)
    (h : ∀ i j, ‖E i*B*E j‖ ≤ δ*‖E i*A*E j‖) :
    ‖B‖ ≤ δ * ‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [unit_rectangle_sum he ho hs B,mul_pow,unit_rectangle_sum he ho hs A,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2

namespace InexactUnits
variable (h : InexactUnits E t H δ R W)
  (he : ∀ i, Projection (E i))
  (ho : ∀ i j, i ≠ j → E i * E j = 0)
  (hs : ∑ i, E i=1)
  (hd : 0 ≤ δ)

include he hd in
theorem one_error (A : Matrix n n ℂ) (i j : I) :
    ‖E i * (((∑ k ∈ t, E k) * H A * (∑ k ∈ t, E k)) -
      ((∑ k, W k k) * matrixExpectation (h.algebra ho) A * (∑ k, W k k))) * E j‖ ≤
        δ * ‖E i * A * E j‖ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,corner_factor,corner_factor,
    h.cut_left ho,h.cut_right ho]
  by_cases hi : i ∈ t
  · by_cases hj : j ∈ t
    · rw [retained_left he ho hi,retained_right he ho hj,← h.bimod,h.expectation_entry ho he]
      apply h.approx i hi j hj
      · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(he i).square]
      · rw [Matrix.mul_assoc,(he j).square]
    · rw [omitted_right ho hj,h.discarded j hj,Matrix.mul_zero,Matrix.mul_zero,
        sub_zero,norm_zero]
      positivity
  · rw [omitted_left ho hi,h.discarded i hi,Matrix.zero_mul,Matrix.zero_mul,
      Matrix.zero_mul,Matrix.zero_mul,sub_zero,norm_zero]
    positivity

include he hs hd in
theorem cut_norm (A : Matrix n n ℂ) :
    ‖((∑ k ∈ t, E k) * H A * (∑ k ∈ t, E k)) -
      ((∑ k, W k k) * matrixExpectation (h.algebra ho) A * (∑ k, W k k))‖ ≤ δ * ‖A‖ := by
  exact unit_global_norm he ho hs hd (h.one_error he ho hd A)

include he hs hd in
theorem cut_delta {A : Matrix n n ℂ} (ha : OpBound A 1) :
    delta ((∑ k ∈ t, E k) * H A * (∑ k ∈ t, E k))
      ((∑ k, W k k) * matrixExpectation (h.algebra ho) A * (∑ k, W k k)) ≤ δ := by
  have ht := norm_scaled_le zero_le_one ha
  rw [norm_scaled] at ht
  rw [delta]
  refine (div_le_div_of_nonneg_right (h.cut_norm he ho hs hd A) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hd ht

include he hs hd in
theorem global_error {ε : ℝ}
    (ht : (1 - ∑ i ∈ t, E i).trace.re ≤ ε * Fintype.card n)
    {A : Matrix n n ℂ} (ha : OpBound A 1) (hb : OpBound (H A) 1) :
    delta (matrixExpectation (h.algebra ho) A) (H A) ≤
      δ + 2 * Real.sqrt ε + 2 * Real.sqrt δ := by
  let P := ∑ i ∈ t, E i
  let Q := ∑ i, W i i
  let B := matrixExpectation (h.algebra ho) A
  have h1 : delta (H A) (P * H A * P) ≤ 2 * Real.sqrt ε :=
    unit_cut_bound (retained_proj he ho t) hb ht
  have h2 : delta B (Q * B * Q) ≤ 2 * Real.sqrt δ :=
    unit_cut_bound (h.total_proj ho) (expectation_bound _ (h.closed ho) ha) h.loss
  have h3 : delta (P * H A * P) (Q * B * Q) ≤ δ := h.cut_delta he ho hs hd ha
  rw [rank_delta_symm]
  rw [rank_delta_symm] at h2
  change delta (H A) B ≤ _
  linarith only [h1,h2,h3,rank_delta_triangle (H A) (P * H A * P) B,
    rank_delta_triangle (P * H A * P) (Q * B * Q) B]

end InexactUnits

end LinearTest.Internal.Improvement
