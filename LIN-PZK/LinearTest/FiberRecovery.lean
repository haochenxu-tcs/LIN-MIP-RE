import LinearTest.FiberIntegral
import LinearTest.FiberHS

/-!
# Corrected recovery in arbitrary measurable families of central-character fibers

The hypotheses on a decomposed representation are the concrete scalar action
and commuting approximant conditions. The approximating section is constructed
here. It is not supplied as part of the input. The error envelope can be any
square-integrable measurable upper bound for the Hilbert–Schmidt errors.
All fibers may have different, possibly infinite, dimension.
-/
noncomputable section
namespace LinearTest.FiberRecovery
open MeasureTheory Filter CentralFiber FiberIntegral
open scoped Topology

variable {X N : Type*} [MeasurableSpace X] {μ : Measure X} [Group N] [Countable N]
  {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]

/-- A single conull set works simultaneously for every element. The action
on a fiber is only required to be scalar on the commutator subgroup. -/
theorem fixed_ae (R : ∀ x, N →* (E x ≃ₗᵢ[ℂ] E x))
    (hc : ∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆,
      ∀ᵐ x ∂μ, ∃ z : ℂ, ∀ u, R x g u = z • u)
    (f : ∀ x, E x) (S : ∀ x, E x →L[ℂ] E x)
    (hs : ∀ g, ∀ᵐ x ∂μ, ∀ u, S x (R x g u) = R x g (S x u))
    {δ : X → ℝ} (he : ∀ᵐ x ∂μ, IsHSBound (S x - field (f x)) (δ x)) :
    ∀ᵐ x ∂μ, (∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆,
      R x g (keep f δ x) = keep f δ x) ∧ ‖keep f δ x - f x‖ ≤ 7 * δ x := by
  have hcall : ∀ᵐ x ∂μ, ∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆,
      ∃ z : ℂ, ∀ u, R x g u = z • u := by
    exact ae_all_iff.mpr fun g => ae_all_iff.mpr (hc g)
  filter_upwards [hcall, ae_all_iff.mpr hs, he] with x hx hh hδ
  exact recover_hs (R x) hx (f x) (S x) hh hδ

/-- A section is measured by its norm and its inner products with test
sections. In a measurable Hilbert field one uses a fundamental family. -/
def Observable {J : Type*} (b : ∀ x, J → E x) (f : ∀ x, E x) : Prop :=
  (Measurable fun x => ‖f x‖) ∧ ∀ j, Measurable fun x => inner (𝕜 := ℂ) (b x j) (f x)

theorem keep_observations {J : Type*} {b : ∀ x, J → E x}
    {f : ∀ x, E x} {δ : X → ℝ} (hf : Observable b f) (hd : Measurable δ) :
    Observable b (keep f δ) := by
  refine ⟨keep_observable hf.1 hd (fun _ u => ‖u‖) (fun _ => norm_zero) hf.1, ?_⟩
  intro j
  exact keep_observable hf.1 hd (fun x u => inner (𝕜 := ℂ) (b x j) u)
    (fun _ => inner_zero_right _) (hf.2 j)

/-- The central-character step of P K.4 and E E.4. It includes measurable
selection, zero fibers, commutator fixedness and the L² estimate. -/
theorem integrated (R : ∀ x, N →* (E x ≃ₗᵢ[ℂ] E x))
    (hc : ∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆,
      ∀ᵐ x ∂μ, ∃ z : ℂ, ∀ u, R x g u = z • u)
    {J : Type*} (b : ∀ x, J → E x)
    (f : ∀ x, E x) (hf : Observable b f) (hi : Integrable (fun x => ‖f x‖^2) μ)
    (S : ∀ x, E x →L[ℂ] E x) (hs : ∀ g, ∀ᵐ x ∂μ, ∀ u, S x (R x g u) = R x g (S x u))
    {δ : X → ℝ} (hd : Measurable δ) (hδ : Integrable (fun x => δ x ^ 2) μ)
    (he : ∀ᵐ x ∂μ, IsHSBound (S x - field (f x)) (δ x)) :
    ∃ v : ∀ x, E x, Observable b v ∧ Integrable (fun x => ‖v x‖^2) μ ∧
      (∀ x, f x = 0 → v x = 0) ∧
      (∀ᵐ x ∂μ, (∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, R x g (v x) = v x) ∧
        ‖v x - f x‖ ≤ 7 * δ x) ∧
      Integrable (fun x => ‖v x - f x‖ ^ 2) μ ∧
      (∫ x, ‖v x - f x‖ ^ 2 ∂μ) ≤ 49 * ∫ x, δ x ^ 2 ∂μ ∧
      Real.sqrt (∫ x, ‖v x - f x‖ ^ 2 ∂μ) ≤ 7 * Real.sqrt (∫ x, δ x ^ 2 ∂μ) := by
  exact ⟨keep f δ, keep_observations hf hd, keep_integrable hf.1 hd hi,
    fun _ hx => keep_zero hx, fixed_ae R hc f S hs he, FiberIntegral.field_bound hf.1 hd hδ⟩

end LinearTest.FiberRecovery
