import Recovery.TCover
import Recovery.HonPhase
import LinearTest.SmoothTagGen

/-! Finite true equations, in the actual alphabet of the uniform tuple.
There is no need for an effective word problem or a change of generators.
The property of the integral tag remains an explicit premise. -/
noncomputable section
namespace LinearTest.Recovery
set_option synthInstance.maxSize 4096
open Finset Words Test Hon
open scoped Classical

variable {I A : Type} [Group A]

theorem eval_word (g : I → A) (w : W I) :
    FreeGroup.lift g (FreeGroup.mk w) = word (Atom.orient g) w := by
  rw [FreeGroup.lift.mk]
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨j,b⟩
    cases b <;> simp only [List.map_cons,List.prod_cons,ih,word] <;> rfl

/-- Lift the kernel words for a generating tuple into verified pairs
of words for its concrete image. -/
theorem realize_words (s : Slot I → A) (φ : A →* Ambient I)
    (hφ : ∀ i, φ (s i) = tag I i)
    (R : Finset (FreeGroup (Slot I))) (hr : ∀ r ∈ R, FreeGroup.lift s r = 1) :
    ∃ Z : Finset (Equation I), Internal.relators (equations Z) = ↑R := by
  have existsWord (x : ↥R) : ∃ w : W (Slot I), FreeGroup.mk w = x.val := by
    rcases x with ⟨⟨u⟩,_⟩
    exact ⟨u,rfl⟩
  choose w hw using existsWord
  have h (x : ↥R) : word (Atom.orient (tag I)) (w x) = word (Atom.orient (tag I)) [] := by
    have h1 := hr _ x.property
    rw [← hw x, eval_word] at h1
    have h2 := congrArg φ h1
    rw [map_one,← word_hom] at h2
    simp only [hφ] at h2
    exact h2
  let z (x : ↥R) : Equation I := ⟨(w x,[]),h x⟩
  have hz (x : ↥R) :
      FreeGroup.mk (z x).val.1 * (FreeGroup.mk (z x).val.2)⁻¹ = x.val := by
    change FreeGroup.mk (w x) * (1 : FreeGroup (Slot I))⁻¹ = _
    rw [hw,inv_one,mul_one]
  refine ⟨univ.image z,?_⟩
  ext t
  constructor
  · rintro ⟨u,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    change FreeGroup.mk (z x).val.1 * (FreeGroup.mk (z x).val.2)⁻¹ ∈ R
    rw [hz]
    exact x.property
  · intro ht
    let x : ↥R := ⟨t,ht⟩
    exact ⟨(z x).val,⟨z x,mem_image_of_mem z (mem_univ x),rfl⟩,hz x⟩

abbrev Phase (I : Type) := Tag.J (MonoidAlgebra ℤ (FreeGroup I)) BitGame.Three

theorem phase_cover (I : Type) [Fintype I] (ht : RelativeT.Property (Phase I) ⊤) :
    ∃ Z : Finset (Equation I), RelativeT.Property (Internal.Presented (equations Z)) ⊤ := by
  let s : Slot I → Phase I := generator FreeGroup.of
  have hs : Subgroup.closure (Set.range s) = ⊤ :=
    generate FreeGroup.of (FreeGroup.closure_range_of I)
  obtain ⟨R,hr,hT⟩ := Kazhdan.Cover.finite_relations s hs ht
  obtain ⟨Z,hZ⟩ := realize_words s (inside (FreeGroup I)) (fun _ => rfl) R hr
  refine ⟨Z,?_⟩
  unfold Internal.Presented
  rw [hZ]
  exact hT

end LinearTest.Recovery
