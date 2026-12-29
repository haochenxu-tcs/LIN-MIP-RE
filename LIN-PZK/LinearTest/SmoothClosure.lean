import LinearTest.Smooth
import LinearTest.DecompLabels
/-! # P J.2 and J.3 from property (T) and asymptotic multiplication

Constants are chosen before the sequence of finite models.
-/
noncomputable section
namespace LinearTest.Smooth
open Hamming ExpanderMass Decomp Equiv Filter
open scoped Classical Topology

variable {Γ I : Type} [Group Γ] [Countable Γ] [Fintype I]

theorem decomposition (a : I → Γ) (h : RelativeT.Property Γ ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ b : ℝ, 0 < b ∧
    ∀ {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
      (σ : ∀ i, Γ → Perm (X i)) {l : Filter ℕ},
    (∀ g k : Γ, Tendsto (fun i => d (σ i g * σ i k) (σ i (g*k))) l (𝓝 0)) →
    ∃ (K : ∀ i, Finset (Set (X i))) (τ : ∀ i, I → Perm (X i)),
      (∀ i, Result (σ i ∘ a) b (K i) (τ i)) ∧
      Tendsto (fun i => price (σ i ∘ a) (K i) (τ i)) l (𝓝 0) := by
  obtain ⟨c,b,_,hb,hs⟩ := smoothing a h ha
  refine ⟨b/4,by positivity,?_⟩
  intro X _ _ σ l hm
  exact sofic_decomposition a σ (c := c) hs hb hm

/-- The conclusions of P J.3 with a single uniform error sequence. -/
def Labels {X : ℕ → Type} [∀ i, Fintype (X i)]
    (σ : ∀ i, I → Perm (X i)) (l : Filter ℕ) (h₀ c : ℝ) : Prop :=
  ∃ (H : ℕ → Type) (_ : ∀ i, Group (H i)) (_ : ∀ i, Fintype (H i))
    (u : ∀ i, H i → Perm (X i)) (ε : ℕ → ℝ),
    Tendsto ε l (𝓝 0) ∧ (∀ i, u i 1 = 1) ∧
    (∀ i a b, d (u i (a*b)) (u i a * u i b) ≤ 2*ε i/h₀ + (2*(2*c)+1)*ε i) ∧
    (∀ i q, defect (σ i) (u i q) ≤ ε i) ∧
    (∀ i a b, a ≠ b → 1 - 2*ε i/h₀ ≤ d (u i a) (u i b)) ∧
    ∀ b : ∀ i, Perm (X i), Tendsto (fun i => defect (σ i) (b i)) l (𝓝 0) →
      ∃ a : ∀ i, H i, Tendsto (fun i => d (u i (a i)) (b i)) l (𝓝 0)

theorem labels (a : I → Γ) (h : RelativeT.Property Γ ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
      (σ : ∀ i, Γ → Perm (X i)) {l : Filter ℕ} {h₀ : ℝ},
    (∀ g k : Γ, Tendsto (fun i => d (σ i g * σ i k) (σ i (g*k))) l (𝓝 0)) →
    0 < h₀ → (∀ᶠ i in l, Expands (σ i ∘ a) h₀) →
    Labels (fun i => σ i ∘ a) l h₀ c := by
  obtain ⟨c,b,hc,hb,hs⟩ := smoothing a h ha
  refine ⟨c,hc,?_⟩
  intro X _ _ σ l h₀ hm he hx
  exact sofic_labels a σ hs hb hc hm he hx

end LinearTest.Smooth
