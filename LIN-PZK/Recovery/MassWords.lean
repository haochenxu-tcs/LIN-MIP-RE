import Recovery.MassSlots

/-!
# Uniformly bounded panel words

The generators used to witness expansion need not themselves be
individual panel moves. A separate length bound for each fixed
generator suffices, with no uniformity in the indices of the group.
-/
noncomputable section
namespace LinearTest.Pruning.Corners.ChamberSlots
open ExpanderMass
open scoped Classical symmDiff

variable {F V E Z J : Type} {G : Corners F V E} (s : G.ChamberSlots Z J)

def Word (D : ℕ) (T : Equiv.Perm Z) : Prop :=
  ∃ w : List (Equiv.Perm Z), (∀ U ∈ w, s.Shared U) ∧ w.prod = T ∧ w.length ≤ D

theorem single {T : Equiv.Perm Z} (hs : s.Shared T) : s.Word 1 T := by
  exact ⟨[T],by simpa using hs,by simp,by simp⟩

theorem append {D N : ℕ} {T U : Equiv.Perm Z} (ht : s.Word D T) (hu : s.Word N U) :
    s.Word (D+N) (T*U) := by
  obtain ⟨w,h,rfl,hw⟩ := ht
  obtain ⟨v,g,rfl,hv⟩ := hu
  refine ⟨w++v,fun W hW => ?_,List.prod_append,?_⟩
  · exact (List.mem_append.mp hW).elim (h W) (g W)
  · rw [List.length_append]
    exact Nat.add_le_add hw hv

variable [Fintype Z]

private theorem subadd (S : Set Z) (T U : Equiv.Perm Z) :
    density (S ∆ ((T*U) ⁻¹' S)) ≤ density (S ∆ (T ⁻¹' S)) + density (S ∆ (U ⁻¹' S)) := by
  have hp (A : Set Z) : density (U ⁻¹' A) = density A := by
    rw [← avg_ind,← avg_ind]
    exact Fintype.expect_equiv U _ _ (fun _ => rfl)
  rw [← hp (S ∆ (T ⁻¹' S))]
  apply density_union_bound
  intro z hz
  simp only [Set.mem_preimage,Set.mem_symmDiff,Set.mem_diff,Equiv.Perm.mul_apply,
    Set.mem_union] at hz ⊢
  tauto

theorem word_bound (B : Set V) {T : Equiv.Perm Z} {D : ℕ} (h : s.Word D T) :
    density (s.pull B ∆ (T ⁻¹' s.pull B)) ≤
      (D:ℝ) * (density (s.bad B) + density (s.bad B)) := by
  obtain ⟨w,hw,rfl,hd⟩ := h
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (add_nonneg (density_nonneg _) (density_nonneg _)))
  clear hd
  induction w with
  | nil =>
    have he : (1 : Equiv.Perm Z) ⁻¹' s.pull B = s.pull B := rfl
    simp [he,density,points]
  | cons U w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,
      List.prod_cons]
    exact (subadd _ _ _).trans (add_le_add (s.panel_bound B U (hw U (List.mem_cons_self)))
      (ih (fun V hV => hw V (List.mem_cons_of_mem _ hV))))

end LinearTest.Pruning.Corners.ChamberSlots
