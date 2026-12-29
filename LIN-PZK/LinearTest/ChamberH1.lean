import LinearTest.ChamberMass
import LinearTest.ChamberSpectral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From the corrected invariant-mass hypothesis to (H1)

Chambers and vertices can have different probability spaces. To use the
mass hypothesis on a fixed vertex function it suffices to lift its strict
square superlevel sets. This avoids a finite invariant-atom decomposition
and makes no assumption of atomicity of the ambient spaces.
-/

noncomputable section
namespace LinearTest.ChamberH1
open MeasureTheory Filter ChamberMass
open scoped InnerProductSpace

variable {X V ι : Type*} [MeasurableSpace X] [MeasurableSpace V]
    {μ : Measure X} {ν : Measure V} {T : ι → X → X} {q : ℕ}

theorem norm_identity (y : Lp ℝ 2 ν) :
    (∫ v, (y v)^2 ∂ν) = ‖y‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- An invariant level set of positive mass would already use strictly
more than the entire squared norm. -/
theorem fixed_bound (hq : 0 < q) (hm : MassFloor μ T q)
    (y : Lp ℝ 2 ν)
    (hlift : ∀ t : ℝ, ∃ s, MeasurableSet s ∧ Invariant μ T s ∧ μ s = ν {v | t < (y v)^2}) :
    ∀ᵐ v ∂ν, |y v| ≤ Real.sqrt q * ‖y‖ := by
  let t : ℝ := q * ‖y‖ ^ 2
  have ht : 0 ≤ t := by unfold t; positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hi := (Lp.memLp y).integrable_sq
  have hn : ν {v | t < (y v)^2} = 0 := by
    by_contra hp
    obtain ⟨s, hs, hT, he⟩ := hlift t
    have h := hm s hs hT (he.symm ▸ pos_iff_ne_zero.mpr hp)
    rw [measureReal_def, he, ← measureReal_def] at h
    have hu := (setIntegral_gt_gt ht hi.integrableOn hp).trans_le
      (setIntegral_le_integral hi (ae_of_all ν fun v => sq_nonneg (y v)))
    rw [norm_identity y] at hu
    have hl : ‖y‖^2 = (1 / (q:ℝ)) * t := by
      unfold t
      rw [← mul_assoc, one_div, inv_mul_cancel₀ hq'.ne', one_mul]
    exact (not_lt_of_ge (hl.trans_le (mul_le_mul_of_nonneg_right h ht))) hu
  have hh : ∀ᵐ v ∂ν, (y v)^2 ≤ t := by
    simpa only [ae_iff, not_le] using hn
  filter_upwards [hh] with v hv
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,Real.sq_sqrt hq'.le]
  exact hv

variable [IsProbabilityMeasure ν]

theorem pairing (hq : 0 < q) (hm : MassFloor μ T q)
    (x y : Lp ℝ 2 ν) (hx : ∀ᵐ v ∂ν, 0 ≤ x v)
    (hlift : ∀ t : ℝ, ∃ s, MeasurableSet s ∧ Invariant μ T s ∧ μ s = ν {v | t < (y v)^2}) :
    ⟪x,y⟫_ℝ ≤ (Real.sqrt q * ∫ v, x v ∂ν) * ‖y‖ := by
  have hi : Integrable (fun v => x v) ν := (Lp.memLp x).integrable (by norm_num)
  rw [L2.inner_def]
  calc
    _ ≤ ∫ v, x v * (Real.sqrt q * ‖y‖) ∂ν := by
      apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) x y) (hi.mul_const _)
      filter_upwards [hx, fixed_bound hq hm y hlift] with v hv hw
      have h := real_inner_le_norm (x v) (y v)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv] at h
      exact h.trans (mul_le_mul_of_nonneg_left hw hv)
    _ = _ := by rw [integral_mul_const]; ring

/-- (H1) with the explicit mass floor from the corrected hypothesis 2.
The input hl is the pre-spectral inequality obtained by conditioning on links. -/
theorem of_mass (hq : 0 < q) (hm : MassFloor μ T q)
    (M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
    (hs : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ)
    (hc : ∀ x, ⟪x, M x⟫_ℝ ≤ ‖x‖^2)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1/2)
    (hl : ∀ x, ⟪x, M x⟫_ℝ ≤ γ * ‖x‖^2 + (1-γ) * ‖M x‖^2)
    (hlift : ∀ y, M y = y → ∀ t : ℝ,
      ∃ s, MeasurableSet s ∧ Invariant μ T s ∧ μ s = ν {v | t < (y v)^2})
    (x : Lp ℝ 2 ν) (hx : ∀ᵐ v ∂ν, 0 ≤ x v) :
    ⟪x, M x⟫_ℝ ≤ q * (∫ v, x v ∂ν)^2 + γ/(1-γ) * ‖x‖^2 := by
  have h := ChamberSpectral.h1 M hs hc hγ0 hγ hl x
    (fun y hy => pairing hq hm x y hx (hlift y hy))
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h

end LinearTest.ChamberH1
