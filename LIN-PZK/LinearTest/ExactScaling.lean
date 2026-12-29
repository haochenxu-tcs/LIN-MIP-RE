import LinearTest.FiberHS

/-!
# Exact HS error and the two scalings of P K.4 / E E.4

The HS norm is represented by its least-bound graph. This avoids assigning
an artificial finite norm to a bounded operator that is not Hilbert–Schmidt.
The calculation works without a dimension or separability hypothesis.
-/

noncomputable section
namespace LinearTest.CentralFiber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem least_scale {A : E →L[ℂ] E} {d t : ℝ}
    (hd : IsLeast {b | IsHSBound A b} d) (ht : 0 < t) :
    IsLeast {b | IsHSBound (t • A) b} (t*d) := by
  refine ⟨hd.1.scale ht.le, ?_⟩
  intro b hb
  have hb' : IsHSBound (t • A) b := hb
  have he := hb'.scale (inv_nonneg.mpr ht.le)
  rw [inv_smul_smul₀ ht.ne'] at he
  have H := mul_le_mul_of_nonneg_left (hd.2 he) ht.le
  rwa [mul_inv_cancel_left₀ ht.ne'] at H

/-- The two least HS errors are exactly in ratio r, and the output estimate
for the vector v on the unit fiber is equivalent to the one for r v. -/
theorem exact_scaling {f : E} (hf : f ≠ 0) (S : E →L[ℂ] E) (v : E) {d : ℝ}
    (hd : IsLeast {b | IsHSBound (S - field f) b} d) :
    let r := ‖f‖
    let u := r⁻¹ • f
    ‖u‖ = 1 ∧
    IsLeast {b | IsHSBound (r⁻¹ • S - rank u) b} (d/r) ∧
    7 * r * (d/r) = 7 * d ∧
    (‖v - u‖ ≤ 7 * (d/r) ↔ ‖r • v - f‖ ≤ 7 * d) := by
  let r := ‖f‖
  let u := r⁻¹ • f
  have hr : 0 < r := norm_pos_iff.mpr hf
  have hu : ‖u‖ = 1 := by
    rw [show u = r⁻¹ • f from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have he : r⁻¹ • S - rank u = r⁻¹ • (S - field f) := by
    rw [smul_sub, show u = r⁻¹ • f from rfl, rank_real, ← smul_smul]
    rfl
  have hscale := least_scale hd (inv_pos.mpr hr)
  have hc : r * (d/r) = d := mul_div_cancel₀ d hr.ne'
  have hv : ‖r • v - f‖ = r * ‖v - u‖ := by
    calc
      _ = ‖r • (v-u)‖ := by rw [smul_sub, show r • u = f from smul_inv_smul₀ hr.ne' f]
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨hu,?_,?_,?_⟩
  · rw [he, div_eq_inv_mul]
    exact hscale
  · rw [mul_assoc, hc]
  · have heq : 7 * d = r * (7 * (d/r)) := by rw [mul_left_comm, hc]
    rw [hv,heq,mul_le_mul_iff_of_pos_left hr]

/-- With an exact input S = field f, the printed normalization has
nonzero operator error for *every* nonzero f of nonunit norm. -/
theorem wrong_scaling {f : E} (hf : f ≠ 0) (hn : ‖f‖ ≠ 1) :
    ‖f‖ • field f ≠ rank (‖f‖⁻¹ • f) := by
  intro heq
  have hr := norm_pos_iff.mpr hf
  have hu : ‖‖f‖⁻¹ • f‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  have h := field_norm (‖f‖⁻¹ • f)
  rw [show field (‖f‖⁻¹ • f) = rank (‖f‖⁻¹ • f) by rw [field,hu,inv_one,one_smul],
      ← heq, hu] at h
  have hend := (least_scale (field_norm f) hr).unique h
  exact hn (by nlinarith)

end LinearTest.CentralFiber
