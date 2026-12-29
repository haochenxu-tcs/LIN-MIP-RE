import LinearTest.StarAlgorithm

/-! # Controlling the size of an orbit without a subsequence split

If any erasures exist then there is an entire free orbit of erasures.
The mass of each vertex or edge batch is bounded in terms of this very
same error and the fixed star degree. If there are none the initial
configuration is already stable.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical

variable {F V E A : Type} [Fintype F] [Group A] [Fintype A]
    [MulAction A F] [MulAction A V] [MulAction A E]
    {G : Corners F V E} (H : G.Action A) {D : ℕ}

include H

theorem erase_lower {i : F} (hi : G.erased i) :
    (Fintype.card A : ℝ) / Fintype.card F ≤ G.error := by
  let s : Finset F := univ.image (fun a : A => a • i)
  have hin : Function.Injective (fun a : A => a • i) := by
    intro a b he
    apply H.free (G.base i)
    simpa only [H.base] using congrArg G.base he
  have hcard : s.card = Fintype.card A := by
    rw [show s = _ from rfl]
    exact (card_image_of_injective _ hin).trans card_univ
  have hs : ∀ j ∈ s, ind (G.erased j) = 1 := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    simp only [ind,if_pos ((H.erased a i).mpr hi)]
  have ht : (∑ j ∈ s, ind (G.erased j)) = Fintype.card A := by
    rw [sum_congr rfl hs,sum_const,hcard,nsmul_eq_mul,mul_one]
  rw [error,Fintype.expect_eq_sum_div_card,← ht]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => (ind_mem _).1)) (by positivity)

theorem vertex_small (hd : ∀ x, (G.star x).card ≤ D)
    {i : F} (hi : G.erased i) (x : V) : G.Bmass (orb A x) ≤ D * G.error := by
  have hb (j : F) : ind (G.base j ∈ orb A x) ≤ ∑ a : A, ind (G.base j = a • x) := by
    by_cases h : G.base j ∈ orb A x
    · rw [ind,if_pos h]
      obtain ⟨a,ha⟩ := h
      exact le_trans (le_of_eq (show (1:ℝ) = ind (G.base j = a • x) by simp [ind,ha]))
        (single_le_sum (f := fun a : A => ind (G.base j = a • x))
          (fun _ _ => (ind_mem _).1) (mem_univ a))
    · rw [ind,if_neg h]
      exact sum_nonneg fun _ _ => (ind_mem _).1
  have hx (a : A) : (𝔼 j, ind (G.base j = a • x)) ≤ D / (Fintype.card F : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he : (∑ j, ind (G.base j = a • x)) = (G.star (a • x)).card := by
      simp only [star,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [he]
    exact_mod_cast hd _
  apply le_trans (expect_le_expect (s := univ) fun j _ => hb j)
  rw [expect_sum_comm]
  apply le_trans (sum_le_sum (s := univ) fun a _ => hx a)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_comm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (erase_lower H hi) (by positivity)

theorem edge_small (hd : ∀ x, (G.star x).card ≤ D)
    {i : F} (hi : G.erased i) (j : F) : G.Rmass (G.batch A j) ≤ 2*D * G.error := by
  have hx (k z : F) (hh : G.edge k ∈ orb A (G.edge z)) : G.base k ∈ orb A (G.base z) := by
    obtain ⟨a,ha⟩ := hh
    rw [← H.edge] at ha
    exact ⟨a,by rw [← H.base,G.edge_base ha]⟩
  have h₁ : G.Rmass (G.batch A j) ≤ G.Bmass (orb A (G.base j)) +
      G.Bmass (orb A (G.base (G.swap j))) := by
    apply le_trans _ (enlarge G.base _ _)
    apply expect_le_expect
    intro k _
    exact ind_mono (Or.imp (hx k j) (hx k (G.swap j)))
  linarith only [h₁,vertex_small H hd hi (G.base j),vertex_small H hd hi (G.base (G.swap j))]

theorem bounded_run [Fintype V] [Fintype E] {p v e : ℝ}
    (hp : 0 < p) (hv : 0 < v) (he : 0 < e)
    (hd : ∀ x, (G.star x).card ≤ D)
    (hcap : ∀ i, G.rate {G.edge i} (G.base i) ≤ 1/p) :
    ∃ B R, G.Path A p v e (2*D*G.error) B R ∧ G.Stable v e B R := by
  by_cases h : ∃ i, G.erased i
  · obtain ⟨i,hi⟩ := h
    apply run H hp hv.le hcap _ (edge_small H hd hi)
    intro x
    have hn : 0 ≤ G.error := expect_nonneg fun _ _ => (ind_mem _).1
    linarith only [vertex_small H hd hi x,mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hn]
  push_neg at h
  exact ⟨∅,∅,empty_path,fun _ _ => by simpa [avg,missing,ind] using hv,
    fun _ _ => by simpa [freq,lost,h,missing,ind] using he⟩

end LinearTest.Pruning.Corners
