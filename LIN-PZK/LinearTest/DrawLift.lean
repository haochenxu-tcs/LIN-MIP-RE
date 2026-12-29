import LinearTest.DrawEliminate

/-! # Integral lifts of the determinant-one external labels in P §6 -/
noncomputable section
namespace LinearTest.Draw
open Matrix
open scoped MatrixGroups Matrix

abbrev Gamma := SL(3,ℤ)

def reduction (m : ℕ) : Gamma →* GroupAt m :=
  SpecialLinearGroup.map (Int.castRingHom (Residue m))

variable {m : ℕ}

def Lifts (A : Mat (Residue m)) : Prop :=
  ∃ B : Mat ℤ, B.det = 1 ∧ (Int.castRingHom (Residue m)).mapMatrix B = A

theorem lift_step (i j : Fin 3) (h : i ≠ j) (c : Residue m) (A : Mat (Residue m))
    (hb : Lifts (transvection i j c * A)) : Lifts A := by
  obtain ⟨B,hd,hb⟩ := hb
  let f := Int.castRingHom (Residue m)
  let x := -(c.val : ℤ)
  have hx : f x = -c := by simp [x,f]
  have he : f.mapMatrix (transvection i j x) = transvection i j (-c) := by
    rw [transvection,transvection,map_add,map_one,RingHom.mapMatrix_apply,map_stdBasisMatrix,hx]
  refine ⟨transvection i j x * B,?_,?_⟩
  · rw [det_mul,det_transvection_of_ne _ _ h,hd,one_mul]
  · change f.mapMatrix (transvection i j x * B) = _
    rw [map_mul,he]
    rw [show f.mapMatrix B = transvection i j c * A from hb,← mul_assoc,
      transvection_mul_transvection_same _ _ h,neg_add_cancel,transvection_zero,one_mul]

theorem reduction_surjective (hm : 0 < m) : Function.Surjective (reduction m) := by
  intro A
  have hq (x : Residue m) : IsUnit x ↔ reduce hm x ≠ 0 :=
    (unit_mod_two hm x).trans isUnit_iff_ne_zero
  have h1 : Lifts (1 : Mat (Residue m)) := ⟨1,det_one,map_one _⟩
  obtain ⟨B,hd,hb⟩ := elementary_three (reduce hm) hq Lifts h1 lift_step A.val A.property
  exact ⟨⟨B,hd⟩,Subtype.ext hb⟩

end LinearTest.Draw
