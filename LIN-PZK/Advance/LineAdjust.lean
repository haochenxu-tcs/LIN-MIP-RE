import Advance.LineProjection

/-! # Uniform control after replacing the distinguished line by a near fixed vector

The relative error in a unit of a retained rectangle is measured against
its own Frobenius norm, so this argument does not depend on ambient rank.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}


theorem residual_corner (hV : P*V=V) (hV' : V*Q=V)
    (hl : P*A=A) (hr : A*Q=A) :
    P*(A-lineProjection V A)=A-lineProjection V A ∧
    (A-lineProjection V A)*Q=A-lineProjection V A := by
  rw [lineProjection,Matrix.mul_sub,hl,Matrix.mul_smul,hV,
    Matrix.sub_mul,hr,Matrix.smul_mul,hV']
  exact ⟨rfl,rfl⟩


theorem line_delta_ge (hr : 0 ≤ ρ) (hs : ρ ≤ 1) :
    ρ ≤ Real.sqrt (100000*ρ) := by
  apply Real.le_sqrt_of_sq_le
  linarith only [mul_le_mul_of_nonneg_left hs hr,hr]

theorem line_scaled_error (hw : ‖F W-W‖^2 ≤ 288*ρ*‖W‖^2) (A : Matrix n n ℂ) :
    ‖F (lineProjection W A)-lineProjection W A‖^2 ≤
      288*ρ*‖lineProjection W A‖^2 := by
  let c := (Wᴴ*A).trace/(Wᴴ*W).trace
  change ‖F (c • W)-c • W‖^2 ≤ 288*ρ*‖c • W‖^2
  rw [map_smul,← smul_sub,norm_smul,norm_smul,mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg ‖c‖)]

theorem test_line_error (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hw : ‖F W-W‖^2 ≤ 288*ρ*‖W‖^2)
    (h : ‖F W-lineProjection V W‖ ≤ 2*ρ*‖W‖) :
    ‖W-lineProjection V W‖^2 ≤ 584*ρ*‖W‖^2 := by
  have h1 := split_add_sq (W-F W) (F W-lineProjection V W)
  rw [sub_add_sub_cancel,norm_sub_rev W (F W)] at h1
  linarith only [h1,hw,pow_le_pow_left₀ (norm_nonneg _) h 2,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ' hρ) (sq_nonneg ‖W‖)]

theorem replace_line_norm (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hv : V ≠ 0) (hw : W ≠ 0) (hL : P*W=W) (hR : W*Q=W)
    (hW : ‖F W-W‖^2 ≤ 288*ρ*‖W‖^2)
    (h : ∀ A, P*A=A → A*Q=A → ‖F A-lineProjection V A‖ ≤ 2*ρ*‖A‖)
    (hl : P*A=A) (hr : A*Q=A) :
    ‖F A-lineProjection W A‖ ≤ Real.sqrt (100000*ρ)*‖A‖ := by
  let Y := A-lineProjection W A
  have h1 := test_line_error hρ hρ' hW (h W hL hR)
  have h2 := perpendicular_compare hv hw h1 (line_residual W A)
  obtain ⟨hy,hy'⟩ := residual_corner hL hR hl hr
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (h Y hy hy') 2
  have h4 := split_add_sq (F Y-lineProjection V Y) (lineProjection V Y)
  rw [sub_add_cancel] at h4
  change ‖lineProjection V Y‖^2 ≤ 584*ρ*‖Y‖^2 at h2
  have h5 : ‖F Y‖^2 ≤ 1176*ρ*‖Y‖^2 := by
    linarith only [h2,h3,h4,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ' hρ) (sq_nonneg ‖Y‖)]
  have h6 := split_add_sq (F Y) (F (lineProjection W A)-lineProjection W A)
  have h7 : F Y + (F (lineProjection W A)-lineProjection W A) = F A-lineProjection W A := by
    unfold Y
    rw [map_sub,sub_add_sub_cancel]
  rw [h7] at h6
  have h8 : ‖Y‖^2+‖lineProjection W A‖^2=‖A‖^2 := line_pythagoras _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [h5,h6,line_scaled_error hW A,congrArg (fun x => ρ*x) h8,
    mul_nonneg hρ (sq_nonneg ‖Y‖),mul_nonneg hρ (sq_nonneg ‖lineProjection W A‖)]

end LinearTest.Internal.Improvement
