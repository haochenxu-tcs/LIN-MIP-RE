import LinearTest.DecompPeel
import LinearTest.DecompResult

/-! # Packing expanding cores with a single quantitative budget
Combine smoothing (on the original graph) and two-sided peeling.
No estimate on the number or relative sizes of the pieces is needed.
-/
noncomputable section
namespace LinearTest.Decomp
open ExpanderMass Finset Equiv
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X]
    {σ : I → Perm X} {h α : ℝ} {K : Finset (Set X)}

structure Pack (σ : I → Perm X) (h : ℝ) (R : Set X) (K : Finset (Set X)) : Prop where
  sub : ∀ C ∈ K, C ⊆ R
  ne : ∀ C ∈ K, C.Nonempty
  core : ∀ C ∈ K, Inner σ (h/2) C
  disj : (↑K : Set (Set X)).PairwiseDisjoint id

theorem packing (ha : 0 ≤ α) {G : Set X} (hs : Smoothing σ h α G) (R : Set X) (hr : R ⊆ G) :
    ∃ K : Finset (Set X), Pack σ h R K ∧
      (∑ C ∈ K, cut σ C) + h/2 * (density R - ∑ C ∈ K, density C) ≤
        cut σ R + 6*α*density R := by
  induction hk : (points R).card using Nat.strong_induction_on generalizing R with
  | h k ih =>
    by_cases hn : R.Nonempty
    · obtain ⟨P,hpr,hpn,hpe,hpb⟩ := smooth_piece ha hs hr hn
      obtain ⟨C,hcp,hcn,hce,hcb⟩ := peel hpe hpn
      have hspl := split hpr
      have hr' : (points (R \ P)).card < k := by
        rw [← hk]
        exact smaller Set.diff_subset (by linarith [pos hpn])
      obtain ⟨L,hl,hcost⟩ := ih _ hr' (R \ P) (Set.diff_subset.trans hr) rfl
      have hd (A) (ha' : A ∈ L) : Disjoint C A := Set.disjoint_left.mpr
        fun _ hx hy => (hl.sub A ha' hy).2 (hcp hx)
      have hnot : C ∉ L := fun h => Set.disjoint_left.mp (hd C h) hcn.choose_spec hcn.choose_spec
      refine ⟨insert C L,⟨?_,?_,?_,?_⟩,?_⟩
      · intro A hA
        rcases mem_insert.mp hA with rfl|hA
        · exact hcp.trans hpr
        · exact (hl.sub A hA).trans Set.diff_subset
      · intro A hA
        rcases mem_insert.mp hA with rfl|hA
        · exact hcn
        · exact hl.ne A hA
      · intro A hA
        rcases mem_insert.mp hA with rfl|hA
        · exact hce
        · exact hl.core A hA
      · rw [coe_insert,Set.pairwiseDisjoint_insert]
        exact ⟨hl.disj,fun A hA _ => hd A hA⟩
      · rw [sum_insert hnot,sum_insert hnot]
        linarith only [hcb,hpb,hcost,congrArg (fun t => h*t) hspl,
          congrArg (fun t => α*t) hspl]
    · have hrz : density R = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hn];simp [density,points]
      refine ⟨∅,⟨by simp,by simp,by simp,by simp⟩,?_⟩
      simpa [hrz] using cut_nn σ R

theorem uncovered (K : Finset (Set X)) (hd : (↑K : Set (Set X)).PairwiseDisjoint id) :
    density (missing K) + (∑ C ∈ K, density C) = density (Set.univ : Set X) := by
  induction K using Finset.induction_on with
  | empty =>
    have he : missing (∅ : Finset (Set X)) = Set.univ := by ext; simp [missing]
    rw [he,sum_empty,add_zero]
  | @insert A K hn ih =>
    rw [coe_insert,Set.pairwiseDisjoint_insert] at hd
    have hsub : A ⊆ missing K := by
      intro x hx B hB
      exact Set.disjoint_left.mp (hd.2 B hB (fun he => hn (he.symm ▸ hB))) hx
    have he : missing (insert A K) = missing K \ A := by ext; simp [missing,and_comm]
    rw [he,sum_insert hn]
    linarith only [ih hd.1,split hsub]

/-- Explicit simultaneous bound for the missed mass and total cut. -/
theorem budget [Nonempty X] (ha : 0 ≤ α) {G : Set X} (hs : Smoothing σ h α G) :
    ∃ K : Finset (Set X), Pack σ h G K ∧
      (∑ C ∈ K, cut σ C) + h/2 * density (missing K) ≤
      (Fintype.card I + h/2) * density Gᶜ + 6*α := by
  obtain ⟨K,hk,hb⟩ := packing ha hs G Set.Subset.rfl
  refine ⟨K,hk,?_⟩
  have hk' := uncovered K hk.disj
  have hu : density (Set.univ : Set X) = 1 := by simp [density,points,div_self,Fintype.card_ne_zero]
  rw [hu] at hk'
  have hc := cut_le σ Gᶜ
  rw [cut_compl] at hc
  have he := density_compl G
  linarith only [hc,hb,congrArg (fun t => h*t) hk',congrArg (fun t => h*t) he,
    mul_le_mul_of_nonneg_left (density_le_one G) ha]

end LinearTest.Decomp
