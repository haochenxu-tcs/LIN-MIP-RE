import LinearTest.SmoothBall
import LinearTest.SmoothClosure
/-! # P Lemma J.1 and Propositions J.2, J.3 in the rooted-ball formulation

The generating set is indexed injectively by I and is closed under inversion.
The hypotheses on loops and inverse labels can be omitted. Agreement of
rooted balls is expressed in terms of endpoints of words.
-/
noncomputable section
namespace LinearTest.Smooth
open Hamming ExpanderMass Decomp Equiv Filter Words
open scoped Classical Topology symmDiff

variable {Γ I : Type} [Group Γ] [Fintype I]
    (a : I → Γ) (h : RelativeT.Property Γ ⊤) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hinj : Function.Injective a) (hi : ∀ i, (a i)⁻¹ ∈ Set.range a)

omit [Group Γ] [Fintype I] in
theorem on_labels (w : Γ → List I) (hw : ∀ i, w (a i) = [i])
    {X : Type} (σ : I → Perm X) :
    (fun g => word σ (w g)) ∘ a = σ := by
  funext i
  simp [hw,word]

include h ha hinj hi in
/-- Local smoothing, P J.1. The strict boundary bound implies nonemptiness. -/
theorem smoothing_radius :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ α : ℝ, 0 < α →
      ∃ R : ℕ, ∀ (X : Type) [Fintype X] (σ : I → Perm X) (s : Set X),
        (∀ x ∈ s, CorrectBall a σ x R) → cost σ s < b * mass s →
        ∃ U : Set X, mass (U ∆ s) ≤ c * cost σ s ∧
          c * cost σ s < mass s / 2 ∧ cost σ U ≤ α * mass U := by
  have hs := reaches a ha hi
  letI : Countable Γ := hs.countable
  obtain ⟨w,hw,hw'⟩ := representatives a hinj hs
  obtain ⟨c,b,hc,hb,H⟩ := smoothing_raw a h ha
  refine ⟨c,b,hc,hb,fun α hα => ?_⟩
  obtain ⟨F,hF⟩ := H α hα
  obtain ⟨R,hR⟩ := ball_laws a w hw F
  refine ⟨R,?_⟩
  intro X _ σ s hgood
  have H' := hF X (fun g => word σ (w g)) s
    (fun t ht x hx => hR X σ x (hgood x hx) t ht)
  rwa [on_labels a w hw' σ] at H'

variable {X : ℕ → Type} [∀ i, Fintype (X i)] (σ : ∀ i, I → Perm (X i)) {l : Filter ℕ}

def Balls : Prop :=
  ∀ r, Tendsto (fun n => density {x | ¬ CorrectBall a (σ n) x r}) l (𝓝 0)

omit [Fintype I] in
include ha hinj hi in
theorem extend_models (hσ : Balls a σ (l := l)) :
    ∃ τ : ∀ i, Γ → Perm (X i), (∀ i, τ i ∘ a = σ i) ∧
    ∀ g k, Tendsto (fun i => d (τ i g * τ i k) (τ i (g*k))) l (𝓝 0) := by
  obtain ⟨w,hw,hw'⟩ := representatives a hinj (reaches a ha hi)
  refine ⟨fun n g => word (σ n) (w g),fun n => on_labels a w hw' (σ n),fun g k => ?_⟩
  obtain ⟨R,hR⟩ := ball_laws a w hw {(g,k)}
  refine squeeze_zero (fun _ => density_nonneg _) (fun i => Decomp.mono ?_) (hσ R)
  intro x hx hc
  exact hx (hR (X i) (σ i) x hc (g,k) (by simp))

include h ha hinj hi in
/-- Labelled expander decomposition, P J.2. The total price includes
both isolated mass and all edited arrows. -/
theorem decomposition_radius :
    ∃ b : ℝ, 0 < b ∧
    ∀ {Y : ℕ → Type} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
      (ρ : ∀ i, I → Perm (Y i)) {L : Filter ℕ},
    Balls a ρ (l := L) →
    ∃ (K : ∀ i, Finset (Set (Y i))) (τ : ∀ i, I → Perm (Y i)),
      (∀ i, Result (ρ i) b (K i) (τ i)) ∧
      Tendsto (fun i => price (ρ i) (K i) (τ i)) L (𝓝 0) := by
  letI : Countable Γ := (reaches a ha hi).countable
  obtain ⟨b,hb,H⟩ := decomposition a h ha
  refine ⟨b,hb,?_⟩
  intro Y _ _ ρ L hρ
  obtain ⟨τ,hτ,hm⟩ := extend_models a ha hinj hi ρ hρ
  simpa only [hτ] using H τ hm

include h ha hinj hi in
/-- Finite labels for approximate centralizers, P J.3. -/
theorem labels_radius :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Y : ℕ → Type} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
      (ρ : ∀ i, I → Perm (Y i)) {L : Filter ℕ} {h₀ : ℝ},
    Balls a ρ (l := L) → 0 < h₀ → (∀ᶠ i in L, Expands (ρ i) h₀) → Labels ρ L h₀ c := by
  letI : Countable Γ := (reaches a ha hi).countable
  obtain ⟨c,hc,H⟩ := labels a h ha
  refine ⟨c,hc,?_⟩
  intro Y _ _ ρ L h₀ hρ he hexp
  obtain ⟨τ,hτ,hm⟩ := extend_models a ha hinj hi ρ hρ
  have he' : ∀ᶠ i in L, Expands (τ i ∘ a) h₀ := by simpa only [hτ] using hexp
  simpa only [hτ] using H τ hm he he'

end LinearTest.Smooth
