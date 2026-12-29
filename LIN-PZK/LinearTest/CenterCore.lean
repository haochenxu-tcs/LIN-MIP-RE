import LinearTest.JointCenter

/-!
# Algebraic center of a finite matrix subalgebra (P L.2)
-/
noncomputable section
namespace LinearTest.Center
open Matrix
open scoped Matrix

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The center as an algebra in the original ambient matrix algebra. -/
def center (C : Subalgebra ℂ (Matrix X X ℂ)) : Subalgebra ℂ (Matrix X X ℂ) :=
  C ⊓ Subalgebra.centralizer ℂ (C : Set (Matrix X X ℂ))

theorem mem_center {C : Subalgebra ℂ (Matrix X X ℂ)} {A : Matrix X X ℂ} :
    A ∈ center C ↔ A ∈ C ∧ ∀ B ∈ C, Commute A B := by
  change (A ∈ C ∧ ∀ B ∈ C, B * A = A * B) ↔ _
  exact and_congr_right fun _ => ⟨fun h B hb => (h B hb).symm, fun h B hb => (h B hb).eq.symm⟩

theorem center_star (C : Subalgebra ℂ (Matrix X X ℂ)) (hstar : ∀ M ∈ C, Mᴴ ∈ C) :
    ∀ A ∈ center C, Aᴴ ∈ center C := by
  intro A ha
  obtain ⟨hc,hm⟩ := mem_center.mp ha
  refine mem_center.mpr ⟨hstar _ hc, fun B hb => ?_⟩
  have h := congrArg conjTranspose (hm Bᴴ (hstar _ hb)).eq.symm
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose] at h
  exact h

theorem center_comm (C : Subalgebra ℂ (Matrix X X ℂ)) :
    ∀ A ∈ center C, ∀ B ∈ center C, Commute A B :=
  fun _ ha _ hb => (mem_center.mp ha).2 _ (mem_center.mp hb).1

end LinearTest.Center
