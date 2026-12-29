import LinearTest.RepairStable

/-!
# P Theorem 4.2 after pruning

Starting with an original corner system and a stable pair of deletion
sets, this proves the distance and agreement conclusions on any
component identified with its surviving positions and equipped with
the indicated torsor coordinates. The same code works for all words.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star Chart Pruning Filter
open scoped BigOperators Classical

def Sufficient (m p : ℕ) (δ η : ℝ) : Prop :=
  0 < η ∧ 0 < δ ∧ δ + η < tol ∧ Pruning.Feasible m tol δ η p ∧ 12 < p ∧
  0 < 1/Real.sqrt p ∧ 1/(p:ℝ) ≤ (1/Real.sqrt p)^2 ∧ 0 ≤ beta (1/Real.sqrt p) η

theorem threshold (m : ℕ) : ∃ (δ η : ℝ) (N : ℕ), ∀ p ≥ N, Sufficient m p δ η := by
  obtain ⟨δ,η,hη,hδ,hh,he⟩ := Chart.eventual m
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  exact ⟨δ,η,N,fun p hp => ⟨hη,hδ,hh,hN p hp⟩⟩

variable {F V E T F₀ V₀ E₀ : Type} [Fintype F] [Fintype F₀] [Fintype E₀]
  {G : Flags F V E T} {H : Corners F₀ V₀ E₀}
  {B : Set V₀} {R : Set E₀} (A : G.Inclusion H B R)
  {p : ℕ} [Fact p.Prime] {U : V → Type}
  [∀ v, AddCommGroup (U v)] [∀ v, Module (ZMod p) (U v)] [∀ v, Fintype (U v)]
  (S : ∀ v, G.Site v p (U v))

variable [Fintype V] [Fintype E] [Fintype T] [Nonempty F]

theorem retained {m M : ℕ} {δ η : ℝ} {D : E → Frame p T}
    (hparam : Sufficient m p δ η)
    (hstable : H.Stable δ η B R) (hsize : A.Sizes p U)
    (hr : ∀ i, D (G.edge (G.swap i)) = D (G.edge i)) (hfit : ∀ v, (S v).Fits D)
    (hf : G.Full) (h₆ : G.Six) (hc : G.Connected)
    (hM : ∀ v, Fintype.card (W (U v) p) ≤ M) :
    (∀ σ π, Respects S σ π → ∀ f ∈ mixedCode S, f ∘ π ∈ mixedCode S) ∧
    (∀ f ∈ mixedCode S, f ≠ 0 → lower (1/Real.sqrt p) η ≤ 𝔼 t, ind (f t ≠ 0)) ∧
    1/5 ≤ lower (1/Real.sqrt p) η ∧
    ∀ X, 2 * glueError S X + 8 * M * G.panelError X < tol/512 →
      ∃ g ∈ mixedCode S, (𝔼 i, G.mismatch (corners S X) g i) ≤
        (12+2*((2*M:ℕ):ℝ)) * glueError S X +
        (1+4*((2*M:ℕ):ℝ)) * (2 * M * G.panelError X) := by
  obtain ⟨he,hv,ht,hparam,hp,hg,hg',hb⟩ := hparam
  have he' : η < 1/2 := by unfold tol at ht;linarith only [ht,hv]
  have hs := A.retention hsize hstable he.le ht
  have hatlas := atlas_of_counts S he' hr hfit hs
  have hb' : beta (1/Real.sqrt p) η < 1/16 := hparam.2.2.1
  have hgap : 2*(beta (1/Real.sqrt p) η/(1-beta (1/Real.sqrt p) η)) +
      beta (1/Real.sqrt p) η < tol/256 := hparam.2.2.2.1
  have hB := A.degree hsize hM
  have hh := G.component hatlas hp hg hg' he.le (by linarith only [he']) hb hb' hgap hf h₆ hc hB
  refine ⟨fun _ _ h _ hm => invariant S h hm,hh.1,?_,?_⟩
  · have hl : beta (1/Real.sqrt p) η / (1-beta (1/Real.sqrt p) η) ≤ 1/10 := by
      apply (div_le_iff₀ (by linarith only [hb'] : 0 < 1 - beta (1/Real.sqrt p) η)).mpr
      linarith only [hb']
    unfold lower
    linarith only [hl]
  · exact fun X => corners_repair S X hp hg hg' he.le he' hb hb' hgap hr hfit hs hf h₆ hc hB hM

omit [Fintype E₀] [Fintype E] [Fintype T] [Nonempty F] in
theorem Inclusion.panel_count (hsize : A.Sizes p U) (X : ∀ v, W (U v) p → ZMod p) :
    Fintype.card F * G.panelError X ≤
      2 * ∑ v, (Fintype.card (W (U v) p):ℝ) * panelTest (X v) := by
  unfold panelError
  rw [Fintype.card_mul_expect,← sum_fiberwise univ G.base (fun i => panelTest (X (G.base i))),mul_sum]
  apply sum_le_sum
  intro v _
  change (∑ i ∈ G.star v, panelTest (X (G.base i))) ≤ _
  rw [sum_congr rfl (show ∀ i ∈ G.star v, panelTest (X (G.base i)) = panelTest (X v) from
    fun i hi => congrArg (fun u => panelTest (X u)) (G.mem_star.mp hi)),sum_const,nsmul_eq_mul,← mul_assoc]
  have hn : (G.star v).card ≤ 2 * Fintype.card (W (U v) p) := by
    rw [← card_image_of_injective _ A.flag.injective,A.stars]
    exact (card_filter_le _ _).trans (hsize.1 v).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (panelTest_nn _)

omit [Fintype E₀] [Fintype E] [Fintype T] [Nonempty F] [Fintype V] [∀ v, Fintype (U v)] in
theorem Inclusion.glue_count (X : ∀ v, W (U v) p → ZMod p) (Y : F₀ → ZMod p)
    (hc : ∀ i, corners S X (G.base i) (G.tri i) = Y (A.flag i))
    (hs : ∀ i, A.flag (G.swap i) = H.swap (A.flag i)) :
    Fintype.card F * glueError S X ≤ ∑ j, ind (Y j ≠ Y (H.swap j)) := by
  unfold glueError
  rw [Fintype.card_mul_expect]
  have ht : (∑ j ∈ univ.image A.flag, ind (Y j ≠ Y (H.swap j))) ≤
      ∑ j, ind (Y j ≠ Y (H.swap j)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (ind_mem _).1
  rw [sum_image A.flag.injective.injOn] at ht
  refine le_trans (le_of_eq ?_) ht
  apply sum_congr rfl
  intro i _
  have he := hc (G.swap i)
  rw [hs,G.tri_swap] at he
  rw [disagree,head,hc i,he]

end LinearTest.Repair.Flags
