import LinearTest.ExpanderMass

/-! # Cutting finite permutation models (P J.2, E D.2)
All masses use the original vertex set. Every label is counted with its own
multiplicity. The sum of the two directed cut terms works without an
assumption about inverse labels.
-/
noncomputable section
namespace LinearTest.Decomp
open ExpanderMass Finset Equiv
open scoped Classical symmDiff

variable {I X : Type} [Fintype I] [Fintype X]

def cut (σ : I → Perm X) (s : Set X) : ℝ := ∑ i, density (boundary (σ i) s)
def across (σ : I → Perm X) (s t : Set X) : ℝ :=
  ∑ i, density {x | x ∈ s ∧ σ i x ∈ t}

theorem mono {A B : Set X} (h : A ⊆ B) : density A ≤ density B := by
  unfold density
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun _ hx =>
    mem_points.mpr (h (mem_points.mp hx))))) (Nat.cast_nonneg _)

theorem split {A B : Set X} (h : A ⊆ B) :
    density A + density (B \ A) = density B := by
  have d : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ ha hx => hx.2 ha
  rw [← density_union d, Set.union_diff_cancel h]

theorem pos {A : Set X} (h : A.Nonempty) : 0 < density A := by
  letI : Nonempty X := ⟨h.choose⟩
  have ha : (points A).Nonempty := ⟨_,mem_points.mpr h.choose_spec⟩
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ha)) (Nat.cast_pos.mpr Fintype.card_pos)

theorem nonempty {A : Set X} (h : 0 < density A) : A.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn] at h
  simp [density,points] at h

theorem edge_balance (s : Set X) (p : Perm X) :
    density (boundary p sᶜ) = density (boundary p s) := by
  have he : density (p ⁻¹' s) = density s := by
    unfold density
    rw [card_bijective p p.bijective (s := points (p ⁻¹' s)) (t := points s)
      (fun x => by simp)]
  have h₁ := split (Set.inter_subset_left (s := s) (t := p ⁻¹' s))
  have h₂ := split (Set.inter_subset_right (s := s) (t := p ⁻¹' s))
  have e₁ : s \ (s ∩ p ⁻¹' s) = boundary p s := by
    ext x
    simp only [boundary,Set.mem_diff,Set.mem_inter_iff,Set.mem_preimage]
    tauto
  have e₂ : p ⁻¹' s \ (s ∩ p ⁻¹' s) = boundary p sᶜ := by
    ext x
    simp only [boundary,Set.mem_diff,Set.mem_inter_iff,Set.mem_preimage,Set.mem_compl_iff]
    tauto
  rw [e₁] at h₁
  rw [e₂,he] at h₂
  exact add_left_cancel (h₂.trans h₁.symm)

variable (σ : I → Perm X)

theorem cut_nn (A : Set X) : 0 ≤ cut σ A := sum_nonneg fun _ _ => density_nonneg _
theorem cut_le (A : Set X) : cut σ A ≤ Fintype.card I * density A := by
  simpa [cut] using
    (sum_le_sum (s := univ) (fun i _ => mono (show boundary (σ i) A ⊆ A from fun _ hx => hx.1)))

theorem cut_compl (A : Set X) : cut σ Aᶜ = cut σ A :=
  sum_congr rfl fun _ _ => edge_balance _ _

theorem across_bound {A B U : Set X} (hA : A ⊆ U) (hB : Disjoint B U) :
    across σ A B ≤ cut σ U := by
  refine sum_le_sum (fun i _ => mono ?_)
  exact fun _ hx => ⟨hA hx.1,Set.disjoint_left.mp hB hx.2⟩

theorem cut_split {A B : Set X} (hd : Disjoint A B) :
    cut σ A + cut σ B = cut σ (A ∪ B) + (across σ A B + across σ B A) := by
  unfold cut across
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have d := Set.disjoint_left.mp hd
  have ab (s t : Set X) (h : Disjoint s t) :
      density (boundary (σ i) s) = density (s \ (σ i ⁻¹' (s ∪ t))) +
        density {x | x ∈ s ∧ σ i x ∈ t} := by
    have he : boundary (σ i) s =
        (s \ (σ i ⁻¹' (s ∪ t))) ∪ {x | x ∈ s ∧ σ i x ∈ t} := by
      ext x
      simp only [boundary,Set.mem_diff,Set.mem_preimage,Set.mem_union,Set.mem_setOf_eq]
      have ht : σ i x ∈ s → σ i x ∉ t := fun hy => Set.disjoint_left.mp h hy
      tauto
    rw [he, density_union]
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2 (Or.inr h₂.2)
  have e : boundary (σ i) (A ∪ B) =
      (A \ (σ i ⁻¹' (A ∪ B))) ∪ (B \ (σ i ⁻¹' (A ∪ B))) := by
    ext x
    simp only [boundary,Set.mem_diff,Set.mem_preimage,Set.mem_union]
    tauto
  rw [ab A B hd, ab B A hd.symm, Set.union_comm B A, e, density_union]
  · ring
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => d h₁.1 h₂.1

theorem cut_diff {A R : Set X} (h : A ⊆ R) :
    cut σ A + cut σ (R \ A) =
      cut σ R + (across σ A (R \ A) + across σ (R \ A) A) := by
  have hd : Disjoint A (R \ A) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  rw [cut_split σ hd, Set.union_diff_cancel h]

theorem smooth_budget (R U : Set X) :
    cut σ (R ∩ U) + cut σ (R \ (R ∩ U)) ≤ cut σ R + 2 * cut σ U := by
  rw [cut_diff σ Set.inter_subset_left,two_mul]
  refine add_le_add le_rfl (add_le_add (across_bound σ Set.inter_subset_right ?_) ?_)
  · exact Set.disjoint_left.mpr fun _ hx hu => hx.2 ⟨hx.1,hu⟩
  · rw [← cut_compl σ U]
    exact across_bound σ (fun _ hx hu => hx.2 ⟨hx.1,hu⟩)
      (Set.disjoint_left.mpr fun _ hx hn => hn hx.2)

end LinearTest.Decomp
