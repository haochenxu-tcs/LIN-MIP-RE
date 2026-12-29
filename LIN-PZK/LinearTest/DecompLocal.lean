import LinearTest.DecompSequence
import LinearTest.Hamming

/-! # Good sets for almost multiplicative actions
The finite list of multiplication laws replaces the radius of a
labelled ball. No asymptotic freeness assumption is used here.
-/
noncomputable section
namespace LinearTest.Decomp
open ExpanderMass Finset Equiv Filter
open scoped Classical Topology symmDiff

variable {Γ I : Type} [Group Γ] [Fintype I]

/-- The local estimate of P J.1 on finite lists of multiplication laws. -/
def LocalSmooth (a : I → Γ) (c h : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ F : Finset (Γ × Γ), ∀ (X : Type) [Fintype X]
    (σ : Γ → Perm X) (s : Set X),
    (∀ t ∈ F, ∀ x ∈ s, σ t.1 (σ t.2 x) = σ (t.1*t.2) x) →
    cut (σ ∘ a) s < h * density s →
    ∃ U : Set X, density (U ∆ s) ≤ c * cut (σ ∘ a) s ∧
      c * cut (σ ∘ a) s < density s / 2 ∧ cut (σ ∘ a) U ≤ α * density U

def region {X : Type} (σ : Γ → Perm X) (F : Finset (Γ × Γ)) :=
  {x : X | ∀ t ∈ F, σ t.1 (σ t.2 x) = σ (t.1 * t.2) x}

variable {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    (a : I → Γ) (σ : ∀ i, Γ → Perm (X i)) {h c : ℝ}

theorem good (F : Finset (Γ × Γ))
    (hm : ∀ g k : Γ, Tendsto (fun i => Hamming.d (σ i g * σ i k) (σ i (g*k))) l (𝓝 0)) :
    Tendsto (fun i => density (region (σ i) F)ᶜ) l (𝓝 0) := by
  refine squeeze_zero (fun i => density_nonneg _) (fun i => ?_)
    (show Tendsto (fun i => ∑ t ∈ F, Hamming.d (σ i t.1 * σ i t.2) (σ i (t.1*t.2))) l (𝓝 0) by
      simpa only [sum_const_zero] using
        (tendsto_finset_sum F (fun t _ => hm t.1 t.2)))
  apply cover_bound F _ (fun t => {x | σ i t.1 (σ i t.2 x) ≠ σ i (t.1*t.2) x})
  intro x hx
  change ¬∀ t ∈ F, σ i t.1 (σ i t.2 x) = σ i (t.1 * t.2) x at hx
  push_neg at hx
  exact hx

variable [∀ i, Nonempty (X i)]

theorem sofic_decomposition (hs : LocalSmooth a c h) (hh : 0 < h)
    (hm : ∀ g k : Γ, Tendsto (fun i => Hamming.d (σ i g * σ i k) (σ i (g*k))) l (𝓝 0)) :
    ∃ (K : ∀ i, Finset (Set (X i))) (τ : ∀ i, I → Perm (X i)),
      (∀ i, Result (σ i ∘ a) (h/4) (K i) (τ i)) ∧
      Tendsto (fun i => price (σ i ∘ a) (K i) (τ i)) l (𝓝 0) := by
  apply sequence _ hh
  intro α ha
  obtain ⟨F,hf⟩ := hs α ha
  refine ⟨fun i => region (σ i) F,good σ F hm,Eventually.of_forall ?_⟩
  intro i A hA he
  obtain ⟨U,h₁,h₂,h₃⟩ := hf _ (σ i) A (fun t ht x hx => hA hx t ht) he
  exact ⟨U,h₁.trans_lt h₂,h₃⟩

end LinearTest.Decomp
