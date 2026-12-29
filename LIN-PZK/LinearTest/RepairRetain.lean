import LinearTest.RepairSite

/-! # Derive the surviving-mask estimates from counting incident positions. -/
noncomputable section
namespace LinearTest.Repair.Flags.Site
open Finset Star Chart
open scoped BigOperators Classical
variable {F V E T : Type} [Fintype F] {G : Flags F V E T}
variable {v : V} {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U]
  [Module (ZMod p) U] [Fintype U] (S : G.Site v p U) {η : ℝ}

def Retention (η : ℝ) :=
    2 * (1-tol) * Fintype.card (W U p) ≤ ((G.star v).card:ℝ) ∧
    ∀ i ∈ G.star v, (1-η) * ((if G.side i = 1 then Fintype.card U else p):ℕ) ≤
      ((G.cell (G.edge i)).card:ℝ)

theorem dense (h : Retention (G:=G) (v:=v) (p:=p) (U:=U) η) : S.chart.Dense := by
  change 1 - tol ≤ 𝔼 x, S.mask x
  rw [Fintype.expect_eq_sum_div_card]
  apply (le_div_iff₀ (by positivity : 0 < (Fintype.card (W U p):ℝ))).mpr
  linarith only [h.1,S.card_star]

omit [Fintype U] in
theorem cell_inj {i : F} (hi : i ∈ G.star v) : Set.InjOn S.θ (G.cell (G.edge i)) := by
  intro j hj k hk h
  have hj' := (mem_filter.mp hj).2
  have hk' := (mem_filter.mp hk).2
  exact S.inj j (G.mem_star.mpr ((G.edge_base hj').trans (G.mem_star.mp hi)))
    k (G.mem_star.mpr ((G.edge_base hk').trans (G.mem_star.mp hi))) h
    (G.side_edge (hj'.trans hk'.symm))

theorem large (he : η < 1/2) (h : Retention (G:=G) (v:=v) (p:=p) (U:=U) η) :
    S.chart.LargePanels := by
  intro i hi
  refine ⟨S.cell_inj hi,?_⟩
  let n := if G.side i = 1 then Fintype.card U else p
  have h' : (1-η) * n ≤ ((G.cell (G.edge i)).card:ℝ) := h.2 i hi
  have hh : (n:ℝ) ≤ 2 * (G.cell (G.edge i)).card := by
    linarith only [h',mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast hh

omit [Fintype U] in
theorem keep_on {I : Type} [Fintype I] [Nonempty I] (τ : I → W U p) (i : F)
    (hi : i ∈ G.star v)
    (hc : (1-η) * Fintype.card I ≤ ((G.cell (G.edge i)).card:ℝ))
    (ht : ∀ j, G.edge j = G.edge i → ∃ b, τ b = S.θ j) :
    (𝔼 a, (1-S.mask (τ a))) ≤ η := by
  have hex (j : F) : ∃ a, j ∈ G.cell (G.edge i) → τ a = S.θ j := by
    by_cases h : j ∈ G.cell (G.edge i)
    · obtain ⟨a,ha⟩ := ht _ (mem_filter.mp h).2
      exact ⟨a,fun _ => ha⟩
    · exact ⟨Classical.arbitrary I,fun hh => (h hh).elim⟩
  choose e he using hex
  have hin : Set.InjOn e (G.cell (G.edge i)) := by
    intro j hj k hk hh
    apply S.cell_inj hi hj hk
    rw [← he _ hj,← he _ hk,hh]
  have hm : ((G.cell (G.edge i)).card:ℝ) ≤ ∑ b, S.mask (τ b) := by
    have h₁ : (∑ b ∈ (G.cell (G.edge i)).image e, S.mask (τ b)) ≤ ∑ b, S.mask (τ b) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ =>
        by rcases S.mask_mem (τ b) with h|h <;> simp [h]
    rw [sum_image hin] at h₁
    apply le_trans _ h₁
    have hh : (∑ _j ∈ G.cell (G.edge i), (1:ℝ)) = (G.cell (G.edge i)).card := by simp
    rw [← hh]
    apply sum_le_sum
    intro j hj
    rw [he _ hj]
    have hne : S.mask (S.θ j) ≠ 0 := S.mask_active.mpr
      ⟨j,G.mem_star.mpr ((G.edge_base (mem_filter.mp hj).2).trans (G.mem_star.mp hi)),rfl⟩
    exact ((S.mask_mem _).resolve_left hne).ge
  rw [expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card]
  have hh := (le_div_iff₀ (by positivity : 0 < (Fintype.card I:ℝ))).mpr (hc.trans hm)
  linarith only [hh]

theorem keeps_row (h : Retention (G:=G) (v:=v) (p:=p) (U:=U) η) : Keeps row S.mask η := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ : ∃ i ∈ G.plus v, S.θ i = w := by
    obtain ⟨i,hi,rfl⟩ := S.mask_active.mp hw
    by_cases hs : G.side i = 1
    · exact ⟨i,mem_filter.mpr ⟨hi,hs⟩,rfl⟩
    · exact ⟨G.flip i,flip_plus (mem_filter.mpr ⟨hi,hs⟩),S.flip i hi⟩
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  apply S.keep_on _ i hi
  · simpa only [if_pos hs] using h.2 i hi
  · exact fun _ hj => S.chart.edge_row hi hs hj

theorem keeps_line (h : Retention (G:=G) (v:=v) (p:=p) (U:=U) η) : Keeps line S.mask η := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ : ∃ i ∈ G.minus v, S.θ i = w := by
    obtain ⟨i,hi,rfl⟩ := S.mask_active.mp hw
    by_cases hs : G.side i = 1
    · exact ⟨G.flip i,flip_minus (mem_filter.mpr ⟨hi,hs⟩),S.flip i hi⟩
    · exact ⟨i,mem_filter.mpr ⟨hi,hs⟩,rfl⟩
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  apply S.keep_on _ i hi
  · simpa only [if_neg hs,ZMod.card] using h.2 i hi
  · exact fun _ hj => S.chart.edge_line hi hs hj

end LinearTest.Repair.Flags.Site
