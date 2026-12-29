import Mathlib.Analysis.Normed.Module.Basic

/-!
# The fiber normalization in P Proposition K.4 / E Proposition E.4

Use the underlying real spaces of vectors E and Hilbert–Schmidt operators F.
The outer product (x,y) ↦ xy* is bilinear over the reals, including on complex
Hilbert spaces. The calculation holds for every real bilinear map B. T acts
by conjugation on operators and R acts on vectors. Only linearity is needed.

This proves the rescaling and fixed-point equivalences for every candidate
vector. Existence of a suitable candidate (K.3) and measurable disintegration
are separate results.
-/

namespace LinearTest.Normalization

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A normalized fiber vector must be paired with S / ‖f‖. Both errors then
scale by exactly ‖f‖, including when the desired error is zero. -/
theorem fiber_rescaling (B : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (R : G → E →ₗ[ℝ] E) (T : H → F →ₗ[ℝ] F) {f : E} (hf : f ≠ 0)
    (S : F) (v : E) :
    let r := ‖f‖
    let u := r⁻¹ • f
    ‖u‖ = 1 ∧
    r • B u u = r⁻¹ • B f f ∧
    ((∀ h, T h (r⁻¹ • S) = r⁻¹ • S) ↔ ∀ h, T h S = S) ∧
    r * ‖r⁻¹ • S - B u u‖ = ‖S - r⁻¹ • B f f‖ ∧
    ((∀ g, R g v = v) ∧ ‖v - u‖ ≤ 7 * ‖r⁻¹ • S - B u u‖ ↔
      (∀ g, R g (r • v) = r • v) ∧ ‖r • v - f‖ ≤ 7 * ‖S - r⁻¹ • B f f‖) := by
  let r := ‖f‖
  let u := r⁻¹ • f
  have hr : 0 < r := norm_pos_iff.mpr hf
  have hu : r • u = f := smul_inv_smul₀ hr.ne' f
  have hn : ‖u‖ = 1 := by
    rw [← one_mul ‖u‖, ← inv_mul_cancel₀ hr.ne', mul_assoc,
      show r * ‖u‖ = ‖r • u‖ by rw [norm_smul r u, Real.norm_eq_abs, abs_of_pos hr],
      hu]
  have hb : r • B u u = r⁻¹ • B f f := by
    rw [← LinearMap.map_smul, hu]
    unfold u
    rw [map_smul, LinearMap.smul_apply]
  have he : r * ‖r⁻¹ • S - B u u‖ = ‖S - r⁻¹ • B f f‖ := by
    calc
      _ = ‖r • (r⁻¹ • S - B u u)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ = _ := by rw [smul_sub, smul_inv_smul₀ hr.ne', hb]
  have hv : r * ‖v - u‖ = ‖r • v - f‖ := by
    calc
      _ = ‖r • (v - u)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ = _ := by rw [smul_sub, hu]
  refine ⟨hn, hb, ?_, he, ?_⟩
  · exact forall_congr' fun h => by
      rw [map_smul, smul_right_inj (inv_ne_zero hr.ne')]
  · apply and_congr
    · exact forall_congr' fun g => by rw [map_smul, smul_right_inj hr.ne']
    · change ‖v - u‖ ≤ 7 * ‖r⁻¹ • S - B u u‖ ↔ ‖r • v - f‖ ≤ 7 * ‖S - r⁻¹ • B f f‖
      rw [← hv, ← he, mul_left_comm (7 : ℝ) r, mul_le_mul_iff_of_pos_left hr]

end LinearTest.Normalization
