import LinearTest.RepairMoments

/-!
# Weighted terminal improvement on incidence complexes

The potential counts the flags whose full directed panel is in
disagreement. Changing a vertex alters both directions of exactly
the affected panels, even if the two endpoints support parallel panels.
-/
noncomputable section
namespace LinearTest.Repair
open Finset
open scoped Classical BigOperators

def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_mem (p : Prop) : ind p ∈ Set.Icc (0:ℝ) 1 := by
  unfold ind;split <;> simp

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · simp [ind,hp,h hp]
  · rw [ind,if_neg hp];exact (ind_mem q).1

theorem ind_or (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq,ind]

namespace Flags
variable {F V E T K : Type} (G : Flags F V E T)


def hit (z : V → T → K) (a : T → K) (i : F) : ℝ :=
  ind (∃ j, G.edge j = G.edge i ∧ a (G.tri j) ≠ z (G.head j) (G.tri j))

def bad (z : V → T → K) (i : F) : ℝ := G.hit z (z (G.base i)) i

theorem bad_mem (z : V → T → K) (i : F) : G.bad z i ∈ Set.Icc (0:ℝ) 1 := ind_mem _

theorem panel_bad (z : V → T → K) : G.Panel (G.bad z) := by
  intro i j h
  unfold bad hit
  rw [G.edge_base h,h]

theorem bad_iff (z : V → T → K) (i : F) : G.bad z i =
    ind (∃ j, G.edge j = G.edge i ∧ z (G.base j) (G.tri j) ≠ z (G.head j) (G.tri j)) := by
  unfold bad hit
  congr 1
  apply propext
  exact exists_congr fun j => and_congr_right fun h => by rw [G.edge_base h]

theorem bad_swap (z : V → T → K) (i : F) : G.bad z (G.swap i) = G.bad z i := by
  have ht (i : F) : G.bad z i ≤ G.bad z (G.swap i) := by
    rw [G.bad_iff,G.bad_iff]
    apply ind_mono
    rintro ⟨j,hj,h⟩
    refine ⟨G.swap j,G.edge_swap hj,?_⟩
    rw [G.tri_swap,G.head_swap]
    exact Ne.symm h
  exact le_antisymm (by simpa using ht (G.swap i)) (ht i)

def mismatch (z : V → T → K) (f : T → K) (i : F) : ℝ :=
  ind (z (G.base i) (G.tri i) ≠ f (G.tri i))

def disagree (z : V → T → K) (i : F) : ℝ :=
  ind (z (G.base i) (G.tri i) ≠ z (G.head i) (G.tri i))

theorem disagree_bad (z : V → T → K) (i : F) : G.disagree z i ≤ G.bad z i := by
  rw [G.bad_iff]
  exact ind_mono fun h => ⟨i,rfl,h⟩

theorem disagree_one {z : V → T → K} {i : F}
    (h : z (G.base i) (G.tri i) ≠ z (G.head i) (G.tri i)) : G.bad z i = 1 := by
  rw [G.bad_iff,ind,if_pos]
  exact ⟨i,rfl,h⟩

theorem opposite_each (z : V → T → K) (i : F) :
    G.disagree z i ≤ G.bad z i * G.bad z (G.flip i) +
      G.bad z (G.swap i) * G.bad z (G.flip (G.swap i)) := by
  rw [G.bad_swap]
  by_cases h : z (G.base i) (G.tri i) = z (G.head i) (G.tri i)
  · unfold disagree ind
    rw [if_neg (not_not.mpr h)]
    exact add_nonneg (mul_nonneg (G.bad_mem _ _).1 (G.bad_mem _ _).1)
      (mul_nonneg (G.bad_mem _ _).1 (G.bad_mem _ _).1)
  have he := G.disagree_one h
  rw [he,one_mul,one_mul]
  by_cases h' : z (G.base i) (G.tri i) = z (G.head (G.flip i)) (G.tri i)
  · have ht : G.bad z (G.flip (G.swap i)) = 1 := by
      apply G.disagree_one
      rw [G.tri_flip,G.tri_swap,G.base_flip,head,G.head_third]
      exact fun hh => h (h'.trans hh.symm)
    rw [ht]
    exact (ind_mem _).2.trans (le_add_of_nonneg_left (G.bad_mem _ _).1)
  · have ht : G.bad z (G.flip i) = 1 := by
      apply G.disagree_one
      rw [G.base_flip,G.tri_flip]
      exact h'
    rw [ht]
    exact (ind_mem _).2.trans (le_add_of_nonneg_right (G.bad_mem _ _).1)

variable [Fintype F]

theorem opposite_joint (z : V → T → K) :
    (𝔼 i, G.disagree z i) ≤ 2 * (𝔼 i, G.bad z i * G.bad z (G.flip i)) := by
  have h := expect_le_expect (s := univ) (fun i _ => G.opposite_each z i)
  rwa [expect_add_distrib,G.swap_expect (fun i => G.bad z i * G.bad z (G.flip i)),← two_mul] at h

def count (z : V → T → K) :=
  (univ.filter fun i => ∃ j, G.edge j = G.edge i ∧
    z (G.base i) (G.tri j) ≠ z (G.head j) (G.tri j)).card

theorem count_eq (z : V → T → K) : (G.count z : ℝ) = ∑ i, G.bad z i := by
  unfold count bad hit ind
  rw [← mul_one (((univ.filter fun i => ∃ j, G.edge j = G.edge i ∧ z (G.base i) (G.tri j) ≠ z (G.head j) (G.tri j)).card) : ℝ), ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl; intro i _; split <;> simp_all

def alter (z : V → T → K) (v : V) (a : T → K) (u : V) :=
  if u = v then a else z u

omit [Fintype F] in
theorem alter_same (z : V → T → K) (v : V) (a : T → K) (i : F) (h : G.base i = v) :
    G.bad (alter z v a) i = G.hit z a i := by
  unfold bad hit
  rw [show alter z v a (G.base i) = a by simp [alter,h]]
  congr 1
  apply propext
  refine exists_congr fun j => and_congr_right fun he => ?_
  have hn : G.head j ≠ v := by
    rw [G.head_edge he,← h]
    exact (G.distinct i).symm
  simp [alter,hn]

omit [Fintype F] in
theorem alter_off (z : V → T → K) (v : V) (a : T → K) (i : F)
    (h : G.base i ≠ v) (h' : G.head i ≠ v) :
    G.bad (alter z v a) i = G.bad z i := by
  unfold bad hit
  rw [show alter z v a (G.base i) = z (G.base i) by simp [alter,h]]
  congr 1
  apply propext
  refine exists_congr fun j => and_congr_right fun he => ?_
  have hn : G.head j ≠ v := by rw [G.head_edge he];exact h'
  simp [alter,hn]

theorem improve (z : V → T → K) (v : V) (a : T → K)
    (hi : G.avg v (G.hit z a) < G.incident (G.bad z) v) :
    G.count (alter z v a) < G.count z := by
  let u := alter z v a
  let r := fun i => if G.base i = v then G.bad z i - G.hit z a i else 0
  have eq (i : F) : G.bad z i - G.bad u i = r i + r (G.swap i) := by
    by_cases h : G.base i = v
    · have hn : G.base (G.swap i) ≠ v := by rw [← h]; exact (G.distinct i).symm
      simp only [r,h,if_pos,hn,if_false,add_zero,u,G.alter_same z v a i h]
    · by_cases h' : G.base (G.swap i) = v
      · rw [← G.bad_swap z i,← G.bad_swap u i,G.alter_same z v a _ h']
        simp [r,h,h']
      · simp [r,h,h',u,G.alter_off z v a i h h']
  have hr : 0 < ∑ i, r i := by
    change (𝔼 i ∈ G.star v, G.hit z a i) < 𝔼 i ∈ G.star v, G.bad z i at hi
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card] at hi
    have hp : 0 < ((G.star v).card : ℝ) := by exact_mod_cast (G.star_pos v).card_pos
    have hh := (div_lt_div_iff_of_pos_right hp).mp hi
    unfold r
    rw [← sum_filter,sum_sub_distrib]
    exact sub_pos.mpr hh
  have hsum : (∑ i, (G.bad z i - G.bad u i)) = (∑ i, (r i + r (G.swap i))) := sum_congr rfl (fun i _ => eq i)
  have hw : (∑ i, r (G.swap i)) = ∑ i, r i := Fintype.sum_equiv G.swap _ _ (fun _ => rfl)
  rw [sum_sub_distrib,sum_add_distrib,hw,← G.count_eq,← G.count_eq] at hsum
  have hlt : (G.count u : ℝ) < G.count z := by linarith only [hsum,hr]
  exact_mod_cast hlt

end Flags
end LinearTest.Repair
