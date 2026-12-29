import LinearTest.DecompComponent
import LinearTest.SmoothClosure

/-! # Selecting a sofic expander with finite labels (P J.2–J.3)
To ensure asymptotic freeness on the selected component we also track
the collision sets for each pair of distinct elements of the group.
The conclusion permits arbitrary countably many nonnegative statistics.
-/
noncomputable section
namespace LinearTest.Decomp
open Hamming ExpanderMass Filter Equiv Finset
open scoped Classical Topology BigOperators

def collision {X : Type} (p q : Perm X) (x : X) : ℝ := if p x = q x then 1 else 0

theorem collision_mean {X Y : Type} [Fintype Y] (p q : Perm X) (e : Y → X) :
    (𝔼 y, collision p q (e y)) = density {y | p (e y) = q (e y)} := by
  rw [expect_eq_sum_div_card,card_univ,density]
  simp only [collision,sum_boole,points,Set.mem_setOf_eq]

theorem collision_eq {X : Type} [Fintype X] [Nonempty X] (p q : Perm X) :
    density {x | p x = q x} = 1 - d p q := by
  have he : {x | p x = q x} = ({x | p x ≠ q x} : Set X)ᶜ := by ext;simp
  rw [he,density_compl]
  rfl

theorem collision_bound {X Y : Type} [Fintype Y] [Nonempty Y] (e : Y → X)
    (p q : Perm X) (r s : Perm Y) :
    1 - d r s ≤ density {y | p (e y) ≠ e (r y)} + density {y | q (e y) ≠ e (s y)}
      + (𝔼 y, collision p q (e y)) := by
  rw [← collision_eq,collision_mean]
  refine le_trans ?_ (add_le_add (density_union_bound (Set.Subset.rfl (s :=
    {y | p (e y) ≠ e (r y)} ∪ {y | q (e y) ≠ e (s y)}))) le_rfl)
  apply density_union_bound
  intro y hy
  by_cases h : p (e y) = e (r y)
  · by_cases h' : q (e y) = e (s y)
    · exact Or.inr (h.trans ((congrArg e hy).trans h'.symm))
    · exact Or.inl (Or.inr h')
  · exact Or.inl (Or.inl h)

variable {Γ I : Type} [Group Γ] [Countable Γ] [Fintype I]

set_option maxHeartbeats 600000 in
theorem sofic_component (a : I → Γ) (hT : RelativeT.Property Γ ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
    ∀ {J : Type} [Countable J] {X : ℕ → Type} [∀ i, Fintype (X i)]
      [∀ i, Nonempty (X i)] {l : Filter ℕ} (σ : ∀ i, Γ → Perm (X i)),
      (∀ g k : Γ, Tendsto (fun i => d (σ i g * σ i k) (σ i (g*k))) l (𝓝 0)) →
      (∀ g k : Γ, g ≠ k → Tendsto (fun i => d (σ i g) (σ i k)) l (𝓝 1)) →
      l ≤ atTop → ∀ F : J → ∀ i, X i → ℝ, (∀ j i x, 0 ≤ F j i x) →
      (∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) →
    ∃ (Y : ℕ → Type) (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, Nonempty (Y i))
      (τ : ∀ i, Γ → Perm (Y i)) (e : ∀ i, Y i ↪ X i),
      (∀ᶠ i in l, Expands (τ i ∘ a) b) ∧
      (∀ g k : Γ, Tendsto (fun i => d (τ i g * τ i k) (τ i (g*k))) l (𝓝 0)) ∧
      (∀ g k : Γ, g ≠ k → Tendsto (fun i => d (τ i g) (τ i k)) l (𝓝 1)) ∧
      (∀ g, Tendsto (fun i => density {y | σ i g (e i y) ≠ e i (τ i g y)}) l (𝓝 0)) ∧
      (∀ j, Tendsto (fun i => 𝔼 y, F j i (e i y)) l (𝓝 0)) ∧
      Smooth.Labels (fun i => τ i ∘ a) l b c := by
  obtain ⟨c,h,hc,hh,hs⟩ := Smooth.smoothing a hT ha
  refine ⟨h/4,c,by positivity,hc,?_⟩
  intro J _ X _ _ l σ hm hfr hl F hn hf
  let W := {p : Γ × Γ // p.1 ≠ p.2}
  let D : J ⊕ W → ∀ i, X i → ℝ := Sum.elim F
    (fun p i => collision (σ i p.val.1) (σ i p.val.2))
  have hd : ∀ k i x, 0 ≤ D k i x := by
    rintro (j|p) i x
    · exact hn _ _ _
    · change 0 ≤ collision _ _ _
      unfold collision
      split <;> norm_num
  have ht : ∀ k, Tendsto (fun i => 𝔼 x, D k i x) l (𝓝 0) := by
    rintro (j|p)
    · exact hf j
    · have hz := (hfr p.val.1 p.val.2 p.property).const_sub 1
      rw [sub_self] at hz
      exact hz.congr' (Eventually.of_forall fun i =>
        ((collision_mean (σ i p.val.1) (σ i p.val.2) id).trans (collision_eq _ _)).symm)
  obtain ⟨Y,f,n,τ,e,he,hm',hb,hf'⟩ := component a σ (c := c) hs hh ha hm hl D hd ht
  refine ⟨Y,f,n,τ,e,he,hm',?_,hb,fun j => hf' (.inl j),
    sofic_labels a τ hs hh hc hm' (by positivity) he⟩
  intro g k hg
  have hz := ((hb g).add (hb k)).add (hf' (.inr ⟨(g,k),hg⟩))
  rw [add_zero,add_zero] at hz
  have ht' : Tendsto (fun i => 1 - d (τ i g) (τ i k)) l (𝓝 0) :=
    squeeze_zero (fun i => sub_nonneg.mpr (d_le_one _ _))
      (fun i => collision_bound (e i) (σ i g) (σ i k) (τ i g) (τ i k)) hz
  simpa only [sub_zero,sub_sub_cancel] using ht'.const_sub 1

end LinearTest.Decomp
