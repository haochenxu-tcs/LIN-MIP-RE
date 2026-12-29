import LinearTest.DecompGraph

/-! # Smoothing the diagonal graph and recovering group labels (P J.3)
The exceptional set for multiplication in the product is tested on
the two coordinates of a graph. This controls the loss uniformly in
the chosen near-centralizer, with no lower bound on graph density.
-/
noncomputable section
namespace LinearTest.Decomp
open Hamming ExpanderMass Filter Equiv Finset
open scoped Classical symmDiff Topology

variable {Γ I : Type} [Group Γ] [Fintype I] (a : I → Γ) {h c : ℝ}

theorem smooth_graphs {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (σ : ∀ i, Γ → Perm (X i)) {l : Filter ℕ}
    (hs : LocalSmooth a c h) (hh : 0 < h) (hc : 0 < c)
    (hm : ∀ g k : Γ, Tendsto (fun i => d (σ i g * σ i k) (σ i (g*k))) l (𝓝 0)) :
    SmoothGraphs (fun i => σ i ∘ a) l c (h/4) := by
  intro η hη
  obtain ⟨F,hF⟩ := hs (η/4) (by positivity)
  let G := fun i => region (σ i) F
  let D : ℝ := Fintype.card I
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hb : Tendsto (fun i => 2*density (G i)ᶜ) l (𝓝 0) := by
    simpa only [mul_zero] using (good σ F hm).const_mul (2 : ℝ)
  have hd : Tendsto (fun i => D * (2*density (G i)ᶜ)) l (𝓝 0) := by
    simpa only [mul_zero] using hb.const_mul D
  have he : Tendsto (fun i => (1+c*D) * (2*density (G i)ᶜ)) l (𝓝 0) := by
    simpa only [mul_zero] using hb.const_mul (1+c*D)
  filter_upwards [hb.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)),
    hd.eventually (gt_mem_nhds (show 0 < h/4 by positivity)),
    he.eventually (gt_mem_nhds hη)] with i hb₁ hd₁ he₁
  intro b hdef
  let T := goodPart b (G i)
  let L := graph b \ T
  let N : ℝ := Fintype.card (X i)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let τ := σ i ∘ a
  let δ := diagPerm ∘ τ
  have hT : T ⊆ graph b := goodPart_sub b _
  have hm₁ : density T * N + density L * N = 1 := by
    rw [← add_mul,show density T + density L = density (graph b) from split hT]
    exact graph_mass b
  have hL : density L * N ≤ 2*density (G i)ᶜ := loss b _
  have hcut : cut δ T * N ≤ defect τ b + D * (density L * N) := by
    have h₁ := mul_le_mul_of_nonneg_right (cut_difference δ hT) hN.le
    rw [add_mul,mul_assoc,show cut δ (graph b) * N = defect τ b from graph_cut τ b] at h₁
    exact h₁
  have hsmall : cut δ T < h * density T := by
    apply lt_of_mul_lt_mul_right _ hN.le
    have ht : 1/2 < density T * N := by linarith only [hm₁,hL.trans_lt hb₁]
    rw [mul_assoc]
    have hd₂ : D * (density L * N) < h/4 :=
      (mul_le_mul_of_nonneg_left hL hD).trans_lt hd₁
    change defect τ b ≤ h/4 at hdef
    linarith only [hcut,hd₂,hdef,mul_lt_mul_of_pos_left ht hh]
  obtain ⟨U,hu,hc₁,hc₂⟩ := hF _ (diagPerm ∘ σ i) T (by
    intro t ht x hx
    have h₁ : x.1 ∈ G i := hx.1.1
    have h₂ : x.2 ∈ G i := (show b x.1 = x.2 from hx.2) ▸ hx.1.2
    exact Prod.ext (h₁ t ht) (h₂ t ht)) hsmall
  change density (U ∆ T) ≤ c * cut δ T at hu
  change c * cut δ T < density T / 2 at hc₁
  change cut δ U ≤ η / 4 * density U at hc₂
  refine ⟨U,?_,?_⟩
  · have htri : density (graph b ∆ U) ≤ density L + density (U ∆ T) := by
      apply density_union_bound
      intro x hx
      have hhx : x ∈ T → x ∈ graph b := fun h' => hT h'
      simp only [L,Set.mem_union,Set.mem_diff,Set.mem_symmDiff] at hx ⊢
      tauto
    have he₂ : (1+c*D) * (density L * N) < η :=
      (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 1+c*D)).trans_lt he₁
    rw [edits_scale]
    change density (graph b ∆ U) * N ≤ c * defect τ b + η
    linarith only [mul_le_mul_of_nonneg_right htri hN.le,mul_le_mul_of_nonneg_right hu hN.le,
      mul_le_mul_of_nonneg_left hcut hc.le,he₂]
  · have htri : density U ≤ density T + density (U ∆ T) := by
      apply density_union_bound
      intro x hx
      simp only [Set.mem_union,Set.mem_symmDiff,Set.mem_diff]
      tauto
    have hU : density U * N ≤ 3/2 := by
      have h₁ : density U ≤ 3/2 * density T := by linarith only [htri,hu,hc₁]
      linarith only [mul_le_mul_of_nonneg_right h₁ hN.le,hm₁,
        mul_nonneg (density_nonneg L) hN.le]
    rw [diagonalError_eq]
    change 2 * (cut δ U * N) ≤ η
    linarith only [mul_le_mul_of_nonneg_right hc₂ hN.le,mul_le_mul_of_nonneg_left hU hη.le,hη]

theorem sofic_labels {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (σ : ∀ i, Γ → Perm (X i)) {l : Filter ℕ} {h₀ : ℝ}
    (hs : LocalSmooth a c h) (hh : 0 < h) (hc : 0 < c)
    (hm : ∀ g k : Γ, Tendsto (fun i => d (σ i g * σ i k) (σ i (g*k))) l (𝓝 0))
    (hh₀ : 0 < h₀) (hexp : ∀ᶠ i in l, Expands (σ i ∘ a) h₀) :
    ∃ (H : ℕ → Type) (_ : ∀ i, Group (H i)) (_ : ∀ i, Fintype (H i))
      (u : ∀ i, H i → Perm (X i)) (ε : ℕ → ℝ),
      Tendsto ε l (𝓝 0) ∧ (∀ i, u i 1 = 1) ∧
      (∀ i a b, d (u i (a*b)) (u i a * u i b) ≤ 2*ε i/h₀ + (2*(2*c)+1)*ε i) ∧
      (∀ i q, defect (σ i ∘ a) (u i q) ≤ ε i) ∧
      (∀ i a b, a ≠ b → 1 - 2*ε i/h₀ ≤ d (u i a) (u i b)) ∧
      ∀ b : ∀ i, Perm (X i), Tendsto (fun i => defect (σ i ∘ a) (b i)) l (𝓝 0) →
        ∃ a : ∀ i, H i, Tendsto (fun i => d (u i (a i)) (b i)) l (𝓝 0) :=
  graph_label_limit _ hh₀ hexp hc.le (by positivity : 0 < h/4)
    (smooth_graphs a σ hs hh hc hm)

end LinearTest.Decomp
