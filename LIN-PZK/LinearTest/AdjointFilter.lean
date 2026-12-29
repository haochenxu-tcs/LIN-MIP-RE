import LinearTest.Adjoint
import LinearTest.UniformFilter

/-!
# Uniform commutator estimates on quotients (P G.2)

The filter may, in particular, come from the tracial ultraproduct. The
scale factor may vary with the dimension, and the group elements in the
conclusion may vary freely between the quotients.
-/

noncomputable section
namespace LinearTest.Adjoint
open Matrix Filter
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

/-- Displacement under conjugation is uniform over the group along any
sequence of finite unitary representations, with arbitrary real rescaling. -/
theorem adjoint_uniform_filter {Γ : Type} [Group Γ] [Countable Γ] {l : Filter ℕ}
    (h : RelativeT.Property Γ ⊤) {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (ρ : ∀ i, Γ →* Matrix.unitaryGroup (n i) ℂ)
    (M : ∀ i, Matrix (n i) (n i) ℂ) (k : ℕ → ℝ)
    (hx : ∀ g ∈ S, Tendsto (fun i => k i * ‖(ρ i g).val * M i - M i * (ρ i g).val‖)
      l (𝓝 0)) (g : ℕ → Γ) :
    Tendsto (fun i => k i * ‖(ρ i (g i)).val * M i - M i * (ρ i (g i)).val‖)
      l (𝓝 0) := by
  have hx' (u : Γ) (hu : u ∈ S) : Tendsto (fun i =>
      ‖rep (ρ i u) ((k i : ℂ) • vec (M i)) - (k i : ℂ) • vec (M i)‖)
      l (𝓝 0) := by
    simp_rw [norm_scaled]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (hx u hu)
  have ht := UniformT.uniform_filter h hS (E := fun i => EuclideanSpace ℂ (n i × n i))
    (fun i => rep.comp (ρ i)) (fun i => (k i : ℂ) • vec (M i)) hx' g
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [MonoidHom.comp_apply, norm_scaled] using ht

/-- Quotient version of the uniformity statement. Generator estimates
are taken on the images in the quotients. -/
theorem quotient_uniform_filter {Γ : Type} [Group Γ] [Countable Γ] {l : Filter ℕ}
    (h : RelativeT.Property Γ ⊤) {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    {F : ℕ → Type} [∀ i, Group (F i)] (q : ∀ i, Γ →* F i)
    (hq : ∀ i, Function.Surjective (q i))
    {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (ρ : ∀ i, F i →* Matrix.unitaryGroup (n i) ℂ)
    (M : ∀ i, Matrix (n i) (n i) ℂ) (k : ℕ → ℝ)
    (hx : ∀ a ∈ S, Tendsto (fun i =>
      k i * ‖(ρ i (q i a)).val * M i - M i * (ρ i (q i a)).val‖)
      l (𝓝 0)) (g : ∀ i, F i) :
    Tendsto (fun i => k i * ‖(ρ i (g i)).val * M i - M i * (ρ i (g i)).val‖)
      l (𝓝 0) := by
  choose u hu using fun i => hq i (g i)
  have ht := adjoint_uniform_filter h hS (fun i => (ρ i).comp (q i)) M k hx u
  simpa only [MonoidHom.comp_apply, hu] using ht

end LinearTest.Adjoint
