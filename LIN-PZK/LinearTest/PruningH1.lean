import LinearTest.Pruning
import LinearTest.LinkAveraging

/-!
# Invariant mass and prefix bounds

Combines the measure-theoretic (H1) proof with the two prefix estimates.
The edge density and the indicator of deleted vertices are both elements
of real L² on the vertex measure. No restrictions on that probability space
beyond the hypotheses of the walk and lifting argument are imposed.
-/

noncomputable section
namespace LinearTest.Pruning
open MeasureTheory Filter ChamberMass
open scoped RealInnerProductSpace

variable {X V ι : Type*} [MeasurableSpace X] [MeasurableSpace V]
    {μ : Measure X} {ν : Measure V} {T : ι → X → X} {q : ℕ} [IsProbabilityMeasure ν]

def mean (ν : Measure V) [IsProbabilityMeasure ν] : Lp ℝ 2 ν →ₗ[ℝ] ℝ where
  toFun x := ∫ v, x v ∂ν
  map_add' x y := by
    rw [← integral_add ((Lp.memLp x).integrable (by norm_num))
        ((Lp.memLp y).integrable (by norm_num))]
    exact integral_congr_ae (Lp.coeFn_add x y)
  map_smul' c x := by
    change (∫ v, (c • x) v ∂ν) = c • ∫ v, x v ∂ν
    rw [← integral_smul]
    exact integral_congr_ae (Lp.coeFn_smul c x)

theorem capped_norm {x : Lp ℝ 2 ν} {a : ℝ}
    (h₀ : ∀ᵐ t ∂ν, 0 ≤ x t) (h₁ : ∀ᵐ t ∂ν, x t ≤ a) :
    ‖x‖ ^ 2 ≤ a * (∫ t, x t ∂ν) := by
  rw [← ChamberH1.norm_identity, ← integral_const_mul]
  apply integral_mono_ae (Lp.memLp x).integrable_sq
    (((Lp.memLp x).integrable (by norm_num)).const_mul _)
  filter_upwards [h₀,h₁] with t ht hu
  rw [sq]
  exact mul_le_mul_of_nonneg_right hu ht

open ChamberIncidence LinkAveraging

omit [IsProbabilityMeasure ν] in
/-- Nonnegative diagonal walk correlations follow from the six directed
pairs of each chamber and the vertex marginal identity. -/
theorem correlation {M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}
    (A : Model μ ν T M) (x : Lp ℝ 2 ν) (hx : ∀ᵐ t ∂ν, 0 ≤ x t) :
    0 ≤ ⟪x,M x⟫ := by
  have h : ∀ᵐ t ∂(ν + ν + ν), 0 ≤ x t := by
    rw [ae_add_measure_iff, ae_add_measure_iff]
    exact ⟨⟨hx,hx⟩,hx⟩
  rw [A.law, ae_add_measure_iff, ae_add_measure_iff] at h
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 6)
  rw [A.walk]
  apply integral_nonneg_of_ae
  filter_upwards [ae_of_ae_map (A.mv 0).aemeasurable h.1.1,
    ae_of_ae_map (A.mv 1).aemeasurable h.1.2,
    ae_of_ae_map (A.mv 2).aemeasurable h.2] with t ha hb hc
  simp only [pairs]
  positivity

/-- (H2) and (H3) for a walk with the invariant-mass input, the link
inequalities, deletion witness counts and local deleted-edge cap of p. 13.
The premise on square superlevel sets states precisely the lifting required
from the vertex space to the chamber space. -/
theorem prefix_of_mass (hq : 0 < q) (hm : MassFloor μ T q)
    (M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
    (hs : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫)
    (hc : ∀ x, ⟪x, M x⟫ ≤ ‖x‖^2)
    (hpos : ∀ x : Lp ℝ 2 ν, (∀ᵐ t ∂ν, 0 ≤ x t) → 0 ≤ ⟪x,M x⟫)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1/2)
    (hl : ∀ x, ⟪x, M x⟫ ≤ γ * ‖x‖^2 + (1-γ) * ‖M x‖^2)
    (hlift : ∀ y, M y = y → ∀ t : ℝ,
      ∃ s, MeasurableSet s ∧ Invariant μ T s ∧ μ s = ν {v | t < (y v)^2})
    (x y : Lp ℝ 2 ν) {p v e b r : ℝ}
    (hx₀ : ∀ᵐ t ∂ν, 0 ≤ x t) (hx₁ : ∀ᵐ t ∂ν, x t ≤ 1)
    (hy₀ : ∀ᵐ t ∂ν, 0 ≤ y t) (hy₁ : ∀ᵐ t ∂ν, y t ≤ 1)
    (hr : (∫ t, x t ∂ν) = r) (hb : (∫ t, y t ∂ν) = b)
    (hcap : ∀ᵐ t ∂ν, x t ≤ v + 1 / p)
    {z w : ℝ} (hv : v * b ≤ r + ⟪y, M y⟫) (he : e * r ≤ z + 2 * w)
    (hz : z ≤ 2 * ⟪x, M y⟫ + γ * Real.sqrt (b * r))
    (hw : w ≤ 2 * ‖x‖ ^ 2 + γ * r) :
    PrefixBounds q (γ / (1-γ)) γ p v e b r := by
  have h1 := ChamberH1.of_mass hq hm M hs hc hγ0 hγ hl hlift
  have hmix : ∀ᵐ t ∂ν, 0 ≤ (Real.sqrt b • x + Real.sqrt r • y) t := by
    filter_upwards [Lp.coeFn_add (Real.sqrt b • x) (Real.sqrt r • y),
      Lp.coeFn_smul (Real.sqrt b) x, Lp.coeFn_smul (Real.sqrt r) y, hx₀, hy₀]
      with t ht ht₁ ht₂ h₁ h₂
    rw [ht, Pi.add_apply, ht₁, ht₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    positivity
  have hsym : ⟪y,M x⟫ = ⟪x,M y⟫ := (real_inner_comm _ _).trans (hs x y)
  refine prefix_bounds M.toLinearMap (mean ν) x y (by positivity)
    (div_nonneg hγ0 (by linarith)) hr hb ?_ ?_ (hpos x hx₀)
    (hpos y hy₀) hsym (h1 _ hmix) (h1 _ hy₀) ?_ hv he hz hw
  · simpa only [hr, one_mul] using capped_norm hx₀ hx₁
  · simpa only [hb, one_mul] using capped_norm hy₀ hy₁
  · simpa only [hr] using capped_norm hx₀ hcap


/-- Prefix estimates directly from a measured triangle model, its link
disintegration and the corrected mass floor. No upper bound on the global
walk or hypothesis about its invariant functions is required. -/
theorem prefix_of_incidence [IsProbabilityMeasure μ] (hq : 0 < q) (hm : MassFloor μ T q)
    {M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}
    {A : Model μ ν T M} {L : V → Link V} {γ : ℝ}
    (h : Disintegration A L) (hγ0 : 0 ≤ γ) (hγ : γ < 1/2)
    (hg : ∀ᵐ t ∂ν, (L t).Upper γ)
    (x y : Lp ℝ 2 ν) {p v e b r : ℝ}
    (hx₀ : ∀ᵐ t ∂ν, 0 ≤ x t) (hx₁ : ∀ᵐ t ∂ν, x t ≤ 1)
    (hy₀ : ∀ᵐ t ∂ν, 0 ≤ y t) (hy₁ : ∀ᵐ t ∂ν, y t ≤ 1)
    (hr : (∫ t, x t ∂ν) = r) (hb : (∫ t, y t ∂ν) = b)
    (hcap : ∀ᵐ t ∂ν, x t ≤ v + 1 / p)
    {z w : ℝ} (hv : v * b ≤ r + ⟪y, M y⟫) (he : e * r ≤ z + 2 * w)
    (hz : z ≤ 2 * ⟪x, M y⟫ + γ * Real.sqrt (b * r))
    (hw : w ≤ 2 * ‖x‖ ^ 2 + γ * r) :
    PrefixBounds q (γ / (1-γ)) γ p v e b r := by
  exact prefix_of_mass hq hm M A.symmetric A.bound (correlation A) hγ0 hγ
    (pre_gap h hg) A.transfer x y hx₀ hx₁ hy₀ hy₁ hr hb hcap hv he hz hw

open scoped Topology

/-- The second use of the invariant-mass hypothesis on p. 14. A limit of
partial unions needs only to lift to an invariant set of the same mass. -/
theorem discarded_of_mass (hq : 0 < q) (hm : MassFloor μ T q)
    (C : ℕ → ℕ → ℝ) (K : ℕ → ℕ)
    (h₀ : ∀ n, C n 0 = 0) (hpos : ∀ n, 0 ≤ C n (K n))
    (hs : ∀ n i, i < K n → C n (i+1) ≤ C n i + 1 / (2*(q:ℝ)))
    (hlift : ∀ (φ j : ℕ → ℕ), StrictMono φ → (∀ n, j n ≤ K (φ n)) →
      ∀ a : ℝ, 0 < a → Tendsto (fun n => C (φ n) (j n)) atTop (𝓝 a) →
        ∃ s, MeasurableSet s ∧ Invariant μ T s ∧ μ.real s = a) :
    Tendsto (fun n => C n (K n)) atTop (𝓝 0) := by
  apply discarded_components (show 0 < (q:ℝ) by exact_mod_cast hq) C K h₀ hpos hs
  intro φ j hφ hj a ha ht
  obtain ⟨s, hmeas, hinv, he⟩ := hlift φ j hφ hj a ha ht
  have h : 0 < μ s := by
    apply pos_iff_ne_zero.mpr
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at he
    exact ha.ne he
  exact (hm s hmeas hinv h).trans_eq he

end LinearTest.Pruning
