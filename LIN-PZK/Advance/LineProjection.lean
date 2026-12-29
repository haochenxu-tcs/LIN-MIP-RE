import Advance.LinePair
import Advance.UnitData

/-! # Orthogonal projection onto one Hilbert–Schmidt line -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}


omit [DecidableEq n] in
theorem gram_trace_ne (hv : V ≠ 0) : (Vᴴ*V).trace ≠ 0 := by
  intro h
  have hh := HS.sq_trace V
  rw [h,Complex.zero_re] at hh
  exact (pow_pos (norm_pos_iff.mpr hv) 2).ne' hh

omit [DecidableEq n] in
theorem gram_trace_real (V : Matrix n n ℂ) : (Vᴴ*V).trace = ((‖V‖^2:ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,HS.sq_trace]
  · rw [Complex.ofReal_im,herm_trace_im (posSemidef_conjTranspose_mul_self V).isHermitian.eq]

theorem line_residual (V X : Matrix n n ℂ) :
    (Vᴴ*(X-lineProjection V X)).trace=0 := by
  by_cases hv : V=0
  · simp [hv]
  rw [lineProjection,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
    div_mul_cancel₀ _ (gram_trace_ne hv),sub_self]

theorem line_pythagoras (V X : Matrix n n ℂ) :
    ‖X-lineProjection V X‖^2 + ‖lineProjection V X‖^2 = ‖X‖^2 := by
  let C := lineProjection V X
  have h : (Cᴴ*(X-C)).trace=0 := by
    change ((((Vᴴ*X).trace / (Vᴴ*V).trace) • V)ᴴ*(X-lineProjection V X)).trace=0
    rw [conjTranspose_smul,Matrix.smul_mul,trace_smul,line_residual,smul_zero]
  rw [Matrix.mul_sub,trace_sub,sub_eq_zero] at h
  change ‖X-C‖^2 + ‖C‖^2 = _
  rw [norm_sub_sq_pair,h,← HS.sq_trace]
  ring

theorem line_le (V X : Matrix n n ℂ) : ‖lineProjection V X‖ ≤ ‖X‖ :=
  le_of_sq_le_sq (by linarith only [line_pythagoras V X,sq_nonneg ‖X-lineProjection V X‖])
    (norm_nonneg _)

theorem residual_le (V X : Matrix n n ℂ) : ‖X-lineProjection V X‖ ≤ ‖X‖ :=
  le_of_sq_le_sq (by linarith only [line_pythagoras V X,sq_nonneg ‖lineProjection V X‖])
    (norm_nonneg _)

theorem line_scaled_sq (V X : Matrix n n ℂ) :
    ‖V‖^2 * ‖lineProjection V X‖^2 = ‖(Vᴴ*X).trace‖^2 := by
  by_cases hv : V=0
  · simp [hv]
  rw [lineProjection,norm_smul,norm_div,gram_trace_real,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  have h := (norm_pos_iff.mpr hv).ne'
  field_simp
  ring

theorem residual_symm (V W : Matrix n n ℂ) :
    ‖V‖^2 * ‖W-lineProjection V W‖^2 = ‖W‖^2 * ‖V-lineProjection W V‖^2 := by
  have he : ‖(Vᴴ*W).trace‖=‖(Wᴴ*V).trace‖ := by
    rw [← Complex.norm_conj (Vᴴ*W).trace,← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose]
  have hh := line_scaled_sq V W
  rw [he] at hh
  linarith only [hh,line_scaled_sq W V,
    congrArg (fun x : ℝ => ‖V‖^2*x) (line_pythagoras V W),
    congrArg (fun x : ℝ => ‖W‖^2*x) (line_pythagoras W V)]

theorem perpendicular_compare (hv : V ≠ 0) (hw : W ≠ 0) {a : ℝ}
    (h : ‖W-lineProjection V W‖^2 ≤ a*‖W‖^2)
    (hx : (Wᴴ*X).trace=0) :
    ‖lineProjection V X‖^2 ≤ a * ‖X‖^2 := by
  have hs : ‖V-lineProjection W V‖^2 ≤ a*‖V‖^2 := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos (norm_pos_iff.mpr hw) 2)).mp
    rw [← residual_symm]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖V‖)]
  have ht : ((V-lineProjection W V)ᴴ*X).trace=(Vᴴ*X).trace := by
    rw [lineProjection,conjTranspose_sub,Matrix.sub_mul,conjTranspose_smul,
      Matrix.smul_mul,trace_sub,trace_smul,hx,smul_zero,sub_zero]
  have hb := trace_pair_sq (V-lineProjection W V) X
  rw [ht] at hb
  apply (mul_le_mul_iff_of_pos_left (pow_pos (norm_pos_iff.mpr hv) 2)).mp
  rw [line_scaled_sq]
  linarith only [hb,mul_le_mul_of_nonneg_right hs (sq_nonneg ‖X‖)]

end LinearTest.Internal.Improvement
