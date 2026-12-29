import LinearTest.DecompTransfer

/-! # Labelled expander decomposition (P J.2, E D.2)
A finite minimization picks one model before the requested error threshold.
This works along arbitrary filters, in particular along free ultrafilters.
-/
noncomputable section
namespace LinearTest.Decomp
open ExpanderMass Finset Equiv Filter
open scoped Classical Topology

variable {I : Type} [Fintype I] {h α : ℝ}

def factor (I : Type) [Fintype I] (h : ℝ) : ℝ :=
  1 + 2 * (1 + Fintype.card I) / h

theorem finite {X : Type} [Fintype X] [Nonempty X] {σ : I → Perm X}
    (hh : 0 < h) (ha : 0 ≤ α) {G : Set X} (hs : Smoothing σ h α G) :
    ∃ K τ, Result σ (h/4) K τ ∧
      price σ K τ ≤ factor I h * ((Fintype.card I + h/2) * density Gᶜ + 6*α) := by
  obtain ⟨K,hk,hb⟩ := budget ha hs
  let k : ℝ := (Fintype.card I + h/2) * density Gᶜ + 6*α
  have nn : 0 ≤ ∑ C ∈ K, cut σ C := sum_nonneg fun C _ => cut_nn σ C
  have hlo : (∑ C ∈ K, cut σ C) ≤ k := by
    unfold k
    linarith only [hb,mul_nonneg hh.le (density_nonneg (missing K))]
  have hhi : density (missing K) ≤ 2*k/h := by
    rw [le_div_iff₀ hh]
    unfold k
    linarith only [hb,nn]
  refine ⟨_,_,hk.result,hk.result.price_le.trans ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hhi (by positivity)) hlo).trans_eq
    (by unfold k factor; ring)

theorem best {X : Type} [Fintype X] (σ : I → Perm X) (h : ℝ) :
    ∃ K τ, Result σ h K τ ∧ ∀ L π, Result σ h L π → price σ K τ ≤ price σ L π := by
  let s := univ.filter (fun p : Finset (Set X) × (I → Perm X) => Result σ h p.1 p.2)
  have he : Result σ h ∅ (fun _ => 1) :=
    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨⟨K,τ⟩,hK,hm⟩ := exists_min_image s (fun p => price σ p.1 p.2)
    ⟨(∅,fun _ => 1),mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact ⟨K,τ,(mem_filter.mp hK).2,fun L π hπ => hm (L,π) (mem_filter.mpr ⟨mem_univ _,hπ⟩)⟩

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {l : Filter ℕ}

/-- Only a family of good regions of asymptotically full measure is
required. Each fixed smoothing accuracy can use its own good regions. -/
theorem sequence (σ : ∀ i, I → Perm (X i)) (hh : 0 < h)
    (hs : ∀ α : ℝ, 0 < α → ∃ G : ∀ i, Set (X i),
      Tendsto (fun i => density (G i)ᶜ) l (𝓝 0) ∧
      ∀ᶠ i in l, Smoothing (σ i) h α (G i)) :
    ∃ (K : ∀ i, Finset (Set (X i))) (τ : ∀ i, I → Perm (X i)),
      (∀ i, Result (σ i) (h/4) (K i) (τ i)) ∧
      Tendsto (fun i => price (σ i) (K i) (τ i)) l (𝓝 0) := by
  choose K τ he hm using fun i => best (σ i) (h/4)
  refine ⟨K,τ,he,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let D := factor I h
  have hD : 0 < D := by unfold D factor; positivity
  let α := ε / (12 * D)
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨G,hg,hg'⟩ := hs α ha
  have hb := (((hg.const_mul (Fintype.card I + h/2)).add_const (6*α)).const_mul D)
  have ht : D * ((Fintype.card I + h/2) * 0 + 6*α) < ε := by
    have ht : D * ((Fintype.card I + h/2) * 0 + 6*α) = ε/2 := by
      unfold α
      field_simp
      ring
    rw [ht]
    exact half_lt_self hε
  filter_upwards [hg',hb.eventually (gt_mem_nhds ht)] with i hi hj
  obtain ⟨L,π,hr,hp⟩ := finite hh ha.le hi
  have hnn : 0 ≤ price (σ i) (K i) (τ i) :=
    add_nonneg (density_nonneg _) (sum_nonneg fun _ _ => density_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  exact ((hm i L π hr).trans hp).trans_lt hj

end LinearTest.Decomp
