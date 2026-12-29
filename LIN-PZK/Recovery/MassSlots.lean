import Recovery.MassCut
import LinearTest.ExpanderMass

/-!
# Pulling low-boundary vertex cuts back to chambers

Use a fixed corner copy as the chamber labels. For each label, take its
two flags and the two flags at each of the two corners reached across
its panels. Such a bundle exists even when the circuit fails to close.
For each generator it is enough that one of the three exposed vertices
is shared before and after the move.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair ExpanderMass
open scoped BigOperators Classical symmDiff

variable {F V E Z J : Type} (G : Corners F V E)

structure ChamberSlots (Z J : Type) where
  flag : (Z × J) ≃ F
  root : J
  radial : ∀ z j, G.base (flag (z,j)) = G.base (flag (z,root)) ∨
    ∃ k, G.base (flag (z,k)) = G.base (flag (z,root)) ∧
      G.head (flag (z,k)) = G.base (flag (z,j))

namespace ChamberSlots

variable {G} (s : G.ChamberSlots Z J)

def Shared (T : Equiv.Perm Z) : Prop :=
  ∀ z, ∃ j k, G.base (s.flag (T z,j)) = G.base (s.flag (z,k))

def pull (B : Set V) := {z | G.base (s.flag (z,s.root)) ∈ B}

def bad (B : Set V) := {z | ∃ j,
  ¬ (G.base (s.flag (z,j)) ∈ B ↔ G.head (s.flag (z,j)) ∈ B)}

theorem consistent (B : Set V) {z : Z} (hz : z ∉ s.bad B) (j : J) :
    G.base (s.flag (z,j)) ∈ B ↔ z ∈ s.pull B := by
  change _ ↔ G.base (s.flag (z,s.root)) ∈ B
  rcases s.radial z j with h | ⟨k,hk,hj⟩
  · rw [h]
  · rw [← hj,← hk]
    exact (not_not.mp fun h => hz ⟨k,h⟩).symm

variable [Fintype F] [Fintype Z] [Fintype J]

theorem average (f : F → ℝ) :
    (𝔼 z, 𝔼 j, f (s.flag (z,j))) = 𝔼 i, f i := by
  rw [← expect_product',univ_product_univ]
  exact Fintype.expect_equiv s.flag _ _ (fun _ => rfl)

theorem avg_ind (S : Set Z) : (𝔼 z, ind (z ∈ S)) = density S := by
  rw [Fintype.expect_eq_sum_div_card,density,points]
  simp only [ind,sum_boole]

theorem bad_bound (B : Set V) :
    density (s.bad B) ≤ (Fintype.card J : ℝ) * (2 * G.edgeGap B) := by
  let f := fun i => ind (G.base i ∈ B ∧ G.head i ∉ B)
  let g := fun i => f i + f (G.swap i)
  have hg (i : F) : 0 ≤ g i := add_nonneg (ind_mem _).1 (ind_mem _).1
  have hw (z : Z) : ind (z ∈ s.bad B) ≤ ∑ j, g (s.flag (z,j)) := by
    by_cases h : z ∈ s.bad B
    · rw [ind,if_pos h]
      obtain ⟨j,hj⟩ := h
      refine le_trans ?_ (single_le_sum (f := fun j => g (s.flag (z,j)))
        (fun _ _ => hg _) (mem_univ j))
      have he (i : F) : G.base (G.swap i) = G.head i := rfl
      unfold g f
      simp only [he,head_swap]
      by_cases hb : G.base (s.flag (z,j)) ∈ B
      · have hn : G.head (s.flag (z,j)) ∉ B := fun hh => hj (iff_of_true hb hh)
        simp [ind,hb,hn]
      · have hn : G.head (s.flag (z,j)) ∈ B := by
          by_contra hh
          exact hj (iff_of_false hb hh)
        simp [ind,hb,hn]
    · rw [ind,if_neg h]
      exact sum_nonneg fun _ _ => hg _
  rw [← avg_ind]
  apply (expect_le_expect fun z _ => hw z).trans_eq
  calc
    _ = 𝔼 z, (Fintype.card J : ℝ) * (𝔼 j, g (s.flag (z,j))) :=
      expect_congr rfl fun z _ => by rw [← card_univ,card_mul_expect]
    _ = (Fintype.card J : ℝ) * (𝔼 i, g i) := by rw [← mul_expect,s.average]
    _ = _ := by
      unfold g
      rw [expect_add_distrib,G.swap_avg,← two_mul]
      rfl

omit [Fintype F] [Fintype J] in
theorem panel_bound (B : Set V) (T : Equiv.Perm Z) (hs : s.Shared T) :
    density (s.pull B ∆ (T ⁻¹' s.pull B)) ≤
      density (s.bad B) + density (s.bad B) := by
  have hp : density (T ⁻¹' s.bad B) = density (s.bad B) := by
    rw [← avg_ind,← avg_ind]
    exact Fintype.expect_equiv T _ _ (fun _ => rfl)
  refine le_trans (b := density (s.bad B) + density (T ⁻¹' s.bad B)) ?_ (by rw [hp])
  apply density_union_bound
  intro z hz
  by_cases h : z ∈ s.bad B
  · exact Or.inl h
  right
  by_contra h'
  obtain ⟨j,k,hjk⟩ := hs z
  have he : T z ∈ s.pull B ↔ z ∈ s.pull B := by
    rw [← s.consistent B (show T z ∉ s.bad B from h') j,← s.consistent B h k,hjk]
  exact hz.elim (fun h => h.2 (he.mpr h.1)) (fun h => h.2 (he.mp h.1))

theorem compare (B : Set V) :
    density (s.pull B) - density (s.bad B) ≤ G.Bmass B ∧
      G.Bmass B ≤ density (s.pull B) + density (s.bad B) := by
  haveI : Nonempty J := ⟨s.root⟩
  let f := fun i => ind (G.base i ∈ B)
  have hw (z : Z) :
      ind (z ∈ s.pull B) - ind (z ∈ s.bad B) ≤ (𝔼 j, f (s.flag (z,j))) ∧
      (𝔼 j, f (s.flag (z,j))) ≤ ind (z ∈ s.pull B) + ind (z ∈ s.bad B) := by
    by_cases h : z ∈ s.bad B
    · rw [show ind (z ∈ s.bad B) = 1 by simp [ind,h]]
      have hi := ind_mem (z ∈ s.pull B)
      constructor
      · exact (sub_nonpos.mpr hi.2).trans (expect_nonneg fun _ _ => (ind_mem _).1)
      · exact (expect_le univ_nonempty (fun _ _ => (ind_mem _).2)).trans
          (le_add_of_nonneg_left hi.1)
    · have he (j : J) : f (s.flag (z,j)) = ind (z ∈ s.pull B) :=
        congrArg ind (propext (s.consistent B h j))
      simp only [he,Fintype.expect_const,ind,if_neg h,sub_zero,add_zero,le_refl,and_self]
  change _ ≤ (𝔼 i, f i) ∧ (𝔼 i, f i) ≤ _
  rw [← avg_ind,← avg_ind,← s.average f,← expect_sub_distrib,← expect_add_distrib]
  exact ⟨expect_le_expect fun z _ => (hw z).1,expect_le_expect fun z _ => (hw z).2⟩

end ChamberSlots
end LinearTest.Pruning.Corners
