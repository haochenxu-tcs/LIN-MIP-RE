import LinearTest.RepairCorners
import LinearTest.RepairOriginal
import LinearTest.StarAlgorithm

/-!
# From a terminal corner-pruning run to retained incidence bounds

The loss in a star splits over its directed panels. A panel is either
missing or its position loss is bounded by the edge cutoff. This gives
the vertex bound without assuming any regularity after pruning.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical
variable {F V E : Type} [Fintype F] (G : Corners F V E)
variable {B : Set V} {R : Set E} {δ η : ℝ}

theorem stable_cell (hs : G.Stable δ η B R) (he : 0 ≤ η) (v : V) (e : E) :
    (∑ i ∈ (G.star v).filter (fun i => G.edge i = e), ind (G.lost B R i)) ≤
    ∑ i ∈ (G.star v).filter (fun i => G.edge i = e), (ind (G.missing B R i) + η) := by
  by_cases h : ((G.star v).filter (fun i => G.edge i = e)).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hiStar,rfl⟩ := mem_filter.mp hi
    have eq : (G.star v).filter (fun j => G.edge j = G.edge i) = G.cell (G.edge i) := by
      ext j
      rw [mem_filter,G.mem_cell,G.mem_star]
      exact ⟨And.right,fun he => ⟨(G.edge_base he).trans (G.mem_star.mp hiStar),he⟩⟩
    rw [eq]
    by_cases hm : G.missing B R i
    · apply sum_le_sum
      intro j hj
      have hh : G.missing B R j := by
        have hj' := G.mem_cell.mp hj
        unfold missing head
        rw [hj',G.edge_base hj',G.edge_head hj']
        exact hm
      rw [show ind (G.missing B R j) = 1 from if_pos hh]
      exact (ind_mem _).2.trans (le_add_of_nonneg_right he)
    · have hh := hs.2 i hm
      have hp : 0 < ((G.cell (G.edge i)).card:ℝ) := by
        exact_mod_cast (show 0 < (G.cell (G.edge i)).card from
          card_pos.mpr ⟨i,G.mem_cell.mpr rfl⟩)
      unfold freq at hh
      rw [expect_eq_sum_div_card] at hh
      have hl := (div_lt_iff₀ hp).mp hh
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ η]
      exact hl.le.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => (ind_mem _).1))
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

theorem stable_star [Fintype E] (hs : G.Stable δ η B R) (he : 0 ≤ η)
    (v : V) (hv : v ∉ B) :
    G.avg v (fun i => ind (G.lost B R i)) < δ + η := by
  have ht := sum_le_sum (s:=univ) fun e _ => G.stable_cell hs he v e
  rw [sum_fiberwise (G.star v) G.edge (fun i => ind (G.lost B R i)),
    sum_fiberwise (G.star v) G.edge (fun i => ind (G.missing B R i) + η)] at ht
  have hh : G.avg v (fun i => ind (G.lost B R i)) ≤
      G.avg v (fun i => ind (G.missing B R i) + η) := by
    unfold avg
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right ht (by positivity)
  apply lt_of_le_of_lt hh
  unfold avg
  rw [expect_add_distrib,expect_const (G.star_pos v)]
  exact add_lt_add_right (hs.1 v hv) _

omit [Fintype F] in
theorem surviving_card {s : Finset F} {P : F → Prop} {ε : ℝ}
    (hp : s.Nonempty) (h : (𝔼 i ∈ s, ind (P i)) < ε) :
    (1-ε) * s.card ≤ ((s.filter (fun i => ¬P i)).card : ℝ) := by
  have hh : (∑ i ∈ s, ind (P i)) + (∑ i ∈ s, ind (¬ P i)) = (s.card:ℝ) := by
    rw [← sum_add_distrib]
    have he (i) : ind (P i) + ind (¬ P i) = 1 := by by_cases hi : P i <;> simp [ind,hi]
    simp [he]
  have ht : (∑ i ∈ s, ind (¬ P i)) = ((s.filter fun i => ¬P i).card:ℝ) := by
    rw [← mul_one (((s.filter fun i => ¬P i).card):ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : P i <;> simp [ind,h]
  rw [expect_eq_sum_div_card] at h
  have hi : 0 < (s.card:ℝ) := by exact_mod_cast hp.card_pos
  linarith only [hh,ht,(div_lt_iff₀ hi).mp h]

end LinearTest.Pruning.Corners

namespace LinearTest.Repair.Flags
open Finset Star Chart Pruning
open scoped BigOperators Classical

variable {F V E T F₀ V₀ E₀ : Type} [Fintype F] [Fintype F₀]
  (G : Flags F V E T) (H : Corners F₀ V₀ E₀)

/-- A component contains every surviving position at its vertices
and every surviving position along each of its panels. -/
structure Inclusion (B : Set V₀) (R : Set E₀) where
  flag : F ↪ F₀
  vert : V → V₀
  live : ∀ v, vert v ∉ B
  panel : ∀ i, ¬ H.missing B R (flag i)
  stars : ∀ v, (G.star v).image flag =
    (H.star (vert v)).filter (fun j => ¬ H.lost B R j)
  cells : ∀ i, (G.cell (G.edge i)).image flag =
    (H.cell (H.edge (flag i))).filter (fun j => ¬ H.lost B R j)

namespace Inclusion
variable {G H} {B : Set V₀} {R : Set E₀} (A : G.Inclusion H B R)
variable {p : ℕ} [Fact p.Prime] {δ η : ℝ} {U : V → Type}
  [∀ v, Fintype (U v)]

def Sizes (p : ℕ) [Fact p.Prime] (U : V → Type) [∀ v, Fintype (U v)] :=
  (∀ v, (H.star (A.vert v)).card = 2 * Fintype.card (W (U v) p)) ∧
  ∀ i, (H.cell (H.edge (A.flag i))).card =
    if G.side i = 1 then Fintype.card (U (G.base i)) else p

theorem degree (h : A.Sizes p U) {M : ℕ} (hm : ∀ v, Fintype.card (W (U v) p) ≤ M) (v : V) :
    (G.star v).card ≤ 2 * M := by
  rw [← card_image_of_injective _ A.flag.injective,A.stars]
  exact (card_filter_le _ _).trans ((h.1 v).le.trans (Nat.mul_le_mul_left _ (hm v)))

theorem retention [Fintype E₀] (h : A.Sizes p U) (hs : H.Stable δ η B R)
    (he : 0 ≤ η) (ht : δ + η < tol) (v : V) :
    Site.Retention (G:=G) (v:=v) (p:=p) (U:=U v) η := by
  constructor
  · have hh := Corners.surviving_card (P:=H.lost B R) (H.star_pos (A.vert v))
      ((H.stable_star hs he _ (A.live v)).trans ht)
    rw [← A.stars,card_image_of_injective _ A.flag.injective,h.1 v] at hh
    push_cast at hh
    linarith only [hh]
  · intro i hi
    have hh := Corners.surviving_card (P:=H.lost B R)
      (show (H.cell (H.edge (A.flag i))).Nonempty from ⟨A.flag i,H.mem_cell.mpr rfl⟩)
      (hs.2 _ (A.panel i))
    rw [← A.cells,card_image_of_injective _ A.flag.injective,h.2 i,G.mem_star.mp hi] at hh
    exact hh

end Inclusion
end LinearTest.Repair.Flags
