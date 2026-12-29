import LinearTest.RepairTransfer

/-! # Affine distance on every retained directed panel. -/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star
open scoped BigOperators Classical
variable {F V E T : Type} {p : ℕ} [Fact p.Prime]
variable {U : Type} [AddCommGroup U] [Fintype U]

theorem affine_restriction (hp : 12 < p) (s : Finset F) (a : F → ZMod p)
    (f : U → ZMod p) (ha : ∀ x y, f (x+y) - f x - f y + f 0 = 0)
    (e : F → U) (hi : Set.InjOn e s) (he : ∀ i ∈ s, f (e i) = a i)
    (hs : Fintype.card U ≤ 2*s.card) (hn : ∃ i ∈ s, a i ≠ 0) :
    (s.card : ℝ) ≤ 2 * ∑ i ∈ s, ind (a i ≠ 0) := by
  obtain ⟨i,hi',hn⟩ := hn
  have hh := affine_distance f ha ⟨e i,by rw [he _ hi'];exact hn⟩
  let g := fun u => 1 - nz (f u)
  have h₁ : (∑ u, g u) ≤ (Fintype.card U:ℝ) * (1/(p:ℝ)) := by
    have h₂ : (𝔼 u, g u) ≤ 1/(p:ℝ) := by
      unfold g
      rw [expect_sub_distrib,Fintype.expect_const]
      unfold cost at hh
      linarith
    simpa only [Fintype.card_mul_expect] using
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (Fintype.card U))
  have h₂ : (∑ i ∈ s, g (e i)) ≤ ∑ u, g u := by
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sub_nonneg.mpr (by rw [nz_ind]; exact (ind_mem _).2)
  have h₃ : (∑ i ∈ s, g (e i)) = (s.card:ℝ) - ∑ i ∈ s, ind (a i ≠ 0) := by
    have h₄ (i) (hi : i ∈ s) : g (e i) = 1 - ind (a i ≠ 0) := by unfold g;rw [he _ hi,nz_ind]
    rw [sum_congr rfl h₄,sum_sub_distrib]
    simp
  have h₄ : 1/(p:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 4 ≤ p by omega))
  have hs' : (Fintype.card U:ℝ) ≤ 2*s.card := by exact_mod_cast hs
  linarith only [h₁,h₂,h₃,hs',mul_le_mul_of_nonneg_left h₄
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card U))]

variable [Fintype F] {G : Flags F V E T}
variable {v : V} [Module (ZMod p) U] (C : G.Chart v p U)
variable {P : E → Submodule (ZMod p) (T → ZMod p)}

namespace Chart

def LargePanels := ∀ i ∈ G.star v, Set.InjOn C.θ (G.cell (G.edge i)) ∧
    (if G.side i = 1 then Fintype.card U else p) ≤ 2*(G.cell (G.edge i)).card

theorem panel_distance (hp : 12 < p) (hs : C.LargePanels) (he : C.PanelModel P)
    (i : F) (hi : i ∈ G.star v) (a : T → ZMod p) (ha : a ∈ P (G.edge i))
    (hn : a (G.tri i) ≠ 0) :
    ((G.cell (G.edge i)).card:ℝ) ≤ 2 * ∑ j ∈ G.cell (G.edge i), ind (a (G.tri j) ≠ 0) := by
  obtain ⟨X,hx,hX⟩ := (he i hi a).mp ha
  obtain ⟨hin,hc⟩ := hs i hi
  have hh : ∃ j ∈ G.cell (G.edge i), a (G.tri j) ≠ 0 := ⟨i,by simp [cell],hn⟩
  by_cases h : G.side i = 1
  · rw [if_pos h] at hx hc
    have hex (j : F) : ∃ b, j ∈ G.cell (G.edge i) → row b (C.θ i) = C.θ j := by
      by_cases hj : j ∈ G.cell (G.edge i)
      · obtain ⟨b,hb⟩ := C.edge_row hi h (mem_filter.mp hj).2
        exact ⟨b,fun _ => hb⟩
      · exact ⟨0,fun h' => (hj h').elim⟩
    choose e he using hex
    refine affine_restriction hp _ (fun j => a (G.tri j)) (fun b => X (row b (C.θ i)))
      (row_affine hx _) e ?_ ?_ hc hh
    · intro j hj k hk h'
      apply hin hj hk
      rw [← he j hj,← he k hk,h']
    · intro j hj
      simp only [he _ hj,hX j (mem_filter.mp hj).2]
  · rw [if_neg h] at hx hc
    have hex (j : F) : ∃ b, j ∈ G.cell (G.edge i) → line b (C.θ i) = C.θ j := by
      by_cases hj : j ∈ G.cell (G.edge i)
      · obtain ⟨b,hb⟩ := C.edge_line hi h (mem_filter.mp hj).2
        exact ⟨b,fun _ => hb⟩
      · exact ⟨0,fun h' => (hj h').elim⟩
    choose e he using hex
    refine affine_restriction hp _ (fun j => a (G.tri j)) (fun b => X (line b (C.θ i)))
      (line_affine hx _) e ?_ ?_ (by rwa [ZMod.card]) hh
    · intro j hj k hk h'
      apply hin hj hk
      rw [← he j hj,← he k hk,h']
    · intro j hj
      simp only [he _ hj,hX j (mem_filter.mp hj).2]

end Chart
end LinearTest.Repair.Flags
