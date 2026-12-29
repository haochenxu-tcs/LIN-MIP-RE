import LinearTest.Normalization
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Integrating the corrected fiber estimate in P K.4 and E E.4

All estimates are for arbitrary measures and a field of normed spaces with
varying fibers. Squared norms are integrable in the conclusions, so a zero
value of the Bochner integral cannot arise from a divergent error integral.

The direct cutoff on central-character fibers retains the given section or
replaces it by zero. Its measurability is proved for every measurable family
of scalar observations. A second calculation handles the original normalized
candidate estimate on nonzero fibers, explicitly including the zero fibers.
-/

noncomputable section
namespace LinearTest.FiberIntegral
open MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integrate a pointwise squared error bound and take its square root. -/
theorem square_transfer {u δ : X → ℝ} (hu : AEStronglyMeasurable u μ)
    (hδ : Integrable (fun x => δ x ^ 2) μ)
    (h : ∀ᵐ x ∂μ, u x ^ 2 ≤ 49 * δ x ^ 2) :
    Integrable (fun x => u x ^ 2) μ ∧
    (∫ x, u x ^ 2 ∂μ) ≤ 49 * ∫ x, δ x ^ 2 ∂μ ∧
    Real.sqrt (∫ x, u x ^ 2 ∂μ) ≤ 7 * Real.sqrt (∫ x, δ x ^ 2 ∂μ) := by
  have hi : Integrable (fun x => u x ^ 2) μ := by
    refine (hδ.const_mul 49).mono' (hu.pow 2) ?_
    filter_upwards [h] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u x))] using hx
  have hb : (∫ x, u x ^ 2 ∂μ) ≤ 49 * ∫ x, δ x ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hi (hδ.const_mul 49) h
  refine ⟨hi, hb, (Real.sqrt_le_sqrt hb).trans ?_⟩
  rw [show (49 : ℝ) = 7 * 7 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_mul_self (by norm_num)]

section Field
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  {f : ∀ x, E x} {δ : X → ℝ}

omit [MeasurableSpace X] in
/-- The good fibers, with a strict inequality at the threshold. -/
def cut (f : ∀ x, E x) (δ : X → ℝ) : Set X := {x | 7 * δ x < ‖f x‖}

omit [MeasurableSpace X] in
/-- A dependent section obtained by cutting the original one. -/
def keep (f : ∀ x, E x) (δ : X → ℝ) (x : X) : E x :=
  if 7 * δ x < ‖f x‖ then f x else 0

theorem cut_measurable (hr : Measurable fun x => ‖f x‖) (hd : Measurable δ) :
    MeasurableSet (cut f δ) :=
  measurableSet_lt (measurable_const.mul hd) hr

omit [MeasurableSpace X] in
theorem keep_zero {x : X} (hx : f x = 0) : keep f δ x = 0 := by
  simp [keep, hx]

/-- A measurable field is often tested by its pairings against a countable
family of reference sections. Each such observation is simply restricted
to the measurable set of retained fibers. -/
theorem keep_observable {Y : Type*} [Zero Y] [MeasurableSpace Y]
    (hr : Measurable fun x => ‖f x‖) (hd : Measurable δ)
    (φ : ∀ x, E x → Y) (hφ : ∀ x, φ x 0 = 0)
    (hm : Measurable fun x => φ x (f x)) :
    Measurable fun x => φ x (keep f δ x) := by
  have he : (fun x => φ x (keep f δ x)) = (cut f δ).indicator (fun x => φ x (f x)) := by
    funext x
    by_cases h : 7 * δ x < ‖f x‖ <;> simp [indicator, cut, keep, h, hφ]
  rw [he]
  exact hm.indicator (cut_measurable hr hd)

theorem keep_integrable (hr : Measurable fun x => ‖f x‖) (hd : Measurable δ)
    (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    Integrable (fun x => ‖keep f δ x‖ ^ 2) μ := by
  have he : (fun x => ‖keep f δ x‖ ^ 2) = (cut f δ).indicator (fun x => ‖f x‖ ^ 2) := by
    funext x
    by_cases h : 7 * δ x < ‖f x‖ <;> simp [indicator, cut, keep, h]
  rw [he]
  exact hf.indicator (cut_measurable hr hd)

/-- The section inherits every property of zero that holds for the
original section on the good fibers, outside the given null set. -/
theorem field_fixed {P : (x : X) → E x → Prop}
    (h0 : ∀ x, P x 0) (h : ∀ᵐ x ∂μ, 7 * δ x < ‖f x‖ → P x (f x)) :
    ∀ᵐ x ∂μ, P x (keep f δ x) := by
  filter_upwards [h] with x hx
  unfold keep
  split
  · exact hx (by assumption)
  · exact h0 x

theorem field_bound (hr : Measurable fun x => ‖f x‖) (hd : Measurable δ)
    (hδ : Integrable (fun x => δ x ^ 2) μ) :
    Integrable (fun x => ‖keep f δ x - f x‖ ^ 2) μ ∧
    (∫ x, ‖keep f δ x - f x‖ ^ 2 ∂μ) ≤ 49 * ∫ x, δ x ^ 2 ∂μ ∧
    Real.sqrt (∫ x, ‖keep f δ x - f x‖ ^ 2 ∂μ) ≤
      7 * Real.sqrt (∫ x, δ x ^ 2 ∂μ) := by
  have he : (fun x => ‖keep f δ x - f x‖) = (cut f δ)ᶜ.indicator (fun x => ‖f x‖) := by
    funext x
    by_cases h : 7 * δ x < ‖f x‖ <;> simp [indicator, cut, keep, h]
  refine square_transfer (u := fun x => ‖keep f δ x - f x‖) ?_ hδ ?_
  · rw [he]
    exact (hr.indicator (cut_measurable hr hd).compl).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    by_cases h : 7 * δ x < ‖f x‖
    · simp only [keep, if_pos h, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    · simp only [keep, if_neg h, zero_sub, norm_neg]
      have h₁ := pow_le_pow_left₀ (norm_nonneg (f x)) (le_of_not_gt h) 2
      nlinarith only [h₁]


/-- A cutoff also works with representatives measurable only up to null
sets, without requiring a complete measure. -/
theorem cut_nullMeasurable (hr : AEMeasurable (fun x => ‖f x‖) μ)
    (hd : AEMeasurable δ μ) : NullMeasurableSet (cut f δ) μ :=
  nullMeasurableSet_lt (aemeasurable_const.mul hd) hr

theorem keep_ae_observable {Y : Type*} [Zero Y] [MeasurableSpace Y]
    (hr : AEMeasurable (fun x => ‖f x‖) μ) (hd : AEMeasurable δ μ)
    (φ : ∀ x, E x → Y) (hφ : ∀ x, φ x 0 = 0)
    (hm : AEMeasurable (fun x => φ x (f x)) μ) :
    AEMeasurable (fun x => φ x (keep f δ x)) μ := by
  have he : (fun x => φ x (keep f δ x)) = (cut f δ).indicator (fun x => φ x (f x)) := by
    funext x
    by_cases h : 7 * δ x < ‖f x‖ <;> simp [indicator, cut, keep, h, hφ]
  rw [he]
  exact hm.indicator₀ (cut_nullMeasurable hr hd)

/-- Any family of approximated fields with vanishing squared-integral
errors yields cut sections arbitrarily close in the direct-integral norm. -/
theorem field_tendsto {ι : Type*} {l : Filter ι} (F : ι → ∀ x, E x) (D : ι → X → ℝ)
    (hr : ∀ i, Measurable fun x => ‖F i x‖) (hd : ∀ i, Measurable (D i))
    (hi : ∀ i, Integrable (fun x => D i x ^ 2) μ)
    (ht : Tendsto (fun i => ∫ x, D i x ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => Real.sqrt (∫ x, ‖keep (F i) (D i) x - F i x‖ ^ 2 ∂μ)) l (𝓝 0) := by
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun i => (field_bound (hr i) (hd i) (hi i)).2.2) ?_
  simpa only [Real.sqrt_zero, mul_zero] using ht.sqrt.const_mul 7

/-- Square integrability of the original section and its error suffices
for square integrability of the output section. -/
theorem output_integrable {w : ∀ x, E x}
    (hw : AEMeasurable (fun x => ‖w x‖) μ)
    (hf : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (he : Integrable (fun x => ‖w x - f x‖ ^ 2) μ) :
    Integrable (fun x => ‖w x‖ ^ 2) μ := by
  refine ((hf.add he).const_mul 2).mono' (hw.aestronglyMeasurable.pow 2) ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_insert' (w x) (f x)) 2).trans add_sq_le

end Field

section Rescale

variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    {F : X → Type*} [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℝ (F x)]
    {G H : Type*}

omit [MeasurableSpace X] in
/-- Rescaling a section whose values were chosen in unit coordinates
is independent of any arbitrary choices made on the zero fibers. -/
def rescale (f v : ∀ x, E x) (x : X) := ‖f x‖ • v x

omit [MeasurableSpace X] in
theorem rescale_zero (f v : ∀ x, E x) {x : X} (h : f x = 0) : rescale f v x = 0 := by
  simp [rescale, h]

omit [MeasurableSpace X] in
theorem rescale_error (f v : ∀ x, E x) (x : X) :
    ‖rescale f v x - f x‖ = ‖f x‖ * ‖v x - ‖f x‖⁻¹ • f x‖ := by
  by_cases h : f x = 0
  · simp [rescale, h]
  have hp := norm_pos_iff.mpr h
  calc
    _ = ‖‖f x‖ • (v x - ‖f x‖⁻¹ • f x)‖ := by
      rw [smul_sub, smul_inv_smul₀ hp.ne']
      rfl
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg hp.le]

/-- For reference pairings, rescaling preserves measurability. -/
theorem rescale_observable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (f v : ∀ x, E x) (hr : Measurable fun x => ‖f x‖)
    (φ : ∀ x, E x →ₗ[ℝ] Y) (hv : Measurable fun x => φ x (v x)) :
    Measurable fun x => φ x (rescale f v x) := by
  simp only [rescale, map_smul]
  exact hr.smul hv

/-- Pointwise normalized estimates for any candidate section imply
unscaled fixedness and the precise integrated factor 7. The hypotheses
on the estimation step are imposed only on nonzero fibers. -/
theorem normalized_transfer (B : ∀ x, E x →ₗ[ℝ] E x →ₗ[ℝ] F x)
    (R : ∀ x, G → E x →ₗ[ℝ] E x) (T : ∀ x, H → F x →ₗ[ℝ] F x)
    (f v : ∀ x, E x) (S : ∀ x, F x)
    (hr : AEMeasurable (fun x => ‖f x‖) μ)
    (hv : AEMeasurable (fun x => ‖v x - ‖f x‖⁻¹ • f x‖) μ)
    (hi : Integrable (fun x => ‖S x - ‖f x‖⁻¹ • B x (f x) (f x)‖ ^ 2) μ)
    (hc : ∀ᵐ x ∂μ, ∀ h, T x h (S x) = S x)
    (hu : ∀ᵐ x ∂μ, f x ≠ 0 →
      (∀ h, T x h (‖f x‖⁻¹ • S x) = ‖f x‖⁻¹ • S x) →
      let u := ‖f x‖⁻¹ • f x
      (∀ g, R x g (v x) = v x) ∧
        ‖v x - u‖ ≤ 7 * ‖‖f x‖⁻¹ • S x - B x u u‖) :
    (∀ᵐ x ∂μ, ∀ g, R x g (rescale f v x) = rescale f v x) ∧
    Integrable (fun x => ‖rescale f v x - f x‖ ^ 2) μ ∧
    (∫ x, ‖rescale f v x - f x‖ ^ 2 ∂μ) ≤
      49 * ∫ x, ‖S x - ‖f x‖⁻¹ • B x (f x) (f x)‖ ^ 2 ∂μ ∧
    Real.sqrt (∫ x, ‖rescale f v x - f x‖ ^ 2 ∂μ) ≤
      7 * Real.sqrt (∫ x, ‖S x - ‖f x‖⁻¹ • B x (f x) (f x)‖ ^ 2 ∂μ) := by
  have hp : ∀ᵐ x ∂μ, (∀ g, R x g (rescale f v x) = rescale f v x) ∧
      ‖rescale f v x - f x‖ ≤ 7 * ‖S x - ‖f x‖⁻¹ • B x (f x) (f x)‖ := by
    filter_upwards [hc, hu] with x hcx hux
    by_cases hz : f x = 0
    · rw [rescale_zero f v hz, hz]
      refine ⟨fun _ => map_zero _, ?_⟩
      rw [sub_zero, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
    have h := Normalization.fiber_rescaling (B x) (R x) (T x) hz (S x) (v x)
    exact h.2.2.2.2.mp (hux hz (h.2.2.1.mpr hcx))
  refine ⟨hp.mono fun _ hx => hx.1,
    square_transfer (u := fun x => ‖rescale f v x - f x‖)
      (δ := fun x => ‖S x - ‖f x‖⁻¹ • B x (f x) (f x)‖) ?_ hi ?_⟩
  · simp only [rescale_error]
    exact (hr.mul hv).aestronglyMeasurable
  · filter_upwards [hp] with x hx
    have h := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
    rw [mul_pow, show (7 : ℝ) ^ 2 = 49 by norm_num] at h
    exact h

end Rescale
end LinearTest.FiberIntegral
