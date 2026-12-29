import LinearTest.TagBitReduction
import Mathlib.Data.Matrix.Basis

/-!
# Elementary middle blocks of the parabolic groups

All elementary operations below allow a noncommutative coefficient ring.
The full ambient representations restrict along the subgroup inclusions.
-/
noncomputable section
namespace LinearTest.Tag
open Matrix SemidirectProduct

variable {R S D : Type} [Ring R] [Ring S] [Fintype D] [DecidableEq D]

def root {i j : D} (h : i ≠ j) (r : R) : (Matrix D D R)ˣ where
  val := 1 + stdBasisMatrix i j r
  inv := 1 + stdBasisMatrix i j (-r)
  val_inv := by simp [Matrix.add_mul,Matrix.mul_add,h.symm,add_assoc,← stdBasisMatrix_add]
  inv_val := by simp [Matrix.add_mul,Matrix.mul_add,h.symm,add_assoc,← stdBasisMatrix_add]

theorem root_add {i j : D} (h : i ≠ j) (r s : R) :
    root h r * root h s = root h (r+s) := by
  apply Units.ext
  simp [root,Matrix.add_mul,Matrix.mul_add,h.symm,stdBasisMatrix_add,add_assoc,add_comm,add_left_comm]

theorem root_commutator {i j k : D} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (r s : R) :
    root hij r * root hjk s * (root hij r)⁻¹ * (root hjk s)⁻¹ = root hik (r*s) := by
  rw [mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simp [root,Matrix.add_mul,Matrix.mul_add,hik.symm,hjk.symm]
  abel

def EL (R D : Type) [Ring R] [Fintype D] [DecidableEq D] : Subgroup (Matrix D D R)ˣ :=
  Subgroup.closure {u | ∃ i j : D, ∃ h : i ≠ j, ∃ r : R, u = root h r}

theorem root_mem {i j : D} (h : i ≠ j) (r : R) : root h r ∈ EL R D :=
  Subgroup.subset_closure ⟨i,j,h,r,rfl⟩

theorem map_root (φ : R →+* S) {i j : D} (h : i ≠ j) (r : R) :
    Units.map φ.mapMatrix.toMonoidHom (root h r) = root h (φ r) := by
  apply Units.ext
  change φ.mapMatrix (1 + stdBasisMatrix i j r) = 1 + stdBasisMatrix i j (φ r)
  rw [map_add,map_one,RingHom.mapMatrix_apply,map_stdBasisMatrix]

theorem map_EL (φ : R →+* S) :
    EL R D ≤ (EL S D).comap (Units.map φ.mapMatrix.toMonoidHom) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,j,h,r,rfl⟩
  change Units.map φ.mapMatrix.toMonoidHom (root h r) ∈ EL S D
  rw [map_root]
  exact root_mem _ _

def J (R D : Type) [Ring R] [Fintype D] [DecidableEq D] : Subgroup (Block R D) :=
  Block.withMiddle (EL R D)

theorem change_J (φ : R →+* S) {t : Block R D} (ht : t ∈ J R D) :
    Block.changeRing φ t ∈ J S D := map_EL φ ht

def Jmap (φ : R →+* S) : J R D →* J S D :=
  ((Block.changeRing φ).comp (J R D).subtype).codRestrict (J S D) (fun t => change_J φ t.property)

theorem row_mem (a : D → R) : Block.row a ∈ J R D := (EL R D).one_mem
theorem col_mem (b : D → R) : Block.col b ∈ J R D := (EL R D).one_mem

theorem J_mark (i : D) :
    let u : J R D := ⟨Block.row (Pi.single i 1),row_mem _⟩
    let v : J R D := ⟨Block.col (Pi.single i 1),col_mem _⟩
    u * v * u⁻¹ * v⁻¹ = ⟨Block.center 1,Block.center_mem _ _⟩ := by
  exact Subtype.ext (Block.center_commutator i 1)

variable {G : Type} [Group G]

def jointEL (G D : Type) [Group G] [Fintype D] [DecidableEq D] : Subgroup (Integral G D) where
  carrier := {t | t.left ∈ J (MonoidAlgebra ℤ G) D}
  one_mem' := (J _ _).one_mem
  mul_mem' := fun {t v} ht hv => (J _ _).mul_mem ht
    ((Block.action_mem (MonoidAlgebra.of ℤ G) (EL _ _) t.right v.left).mpr hv)
  inv_mem' := fun {t} ht =>
    (Block.action_mem (MonoidAlgebra.of ℤ G) (EL _ _) t.right⁻¹ t.left⁻¹).mpr ((J _ _).inv_mem ht)

theorem mark_mem : mark G D ∈ jointEL G D :=
  Block.center_mem (EL (MonoidAlgebra ℤ G) D) 1

theorem polynomial_mem {p : ℕ} (l : List (G × ZMod p)) :
    polynomial inr (mark G D) l ∈ jointEL G D := by
  unfold polynomial
  apply Subgroup.list_prod_mem
  intro _ hm
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  have hu : inr a.1 ∈ jointEL G D := (J _ _).one_mem
  exact (jointEL G D).mul_mem ((jointEL G D).mul_mem hu
    ((jointEL G D).pow_mem mark_mem _)) ((jointEL G D).inv_mem hu)

namespace Bits
variable {I : Type} [DecidableEq I]
variable (A : Type) [CommRing A]

def chartEL (G D I : Type) [Group G] [Fintype D] [DecidableEq D] :
    Subgroup (Original A G D I) where
  carrier := {t | ∀ i, t.left i ∈ J (MonoidAlgebra A G) D}
  one_mem' := fun _ => (J _ _).one_mem
  mul_mem' := fun {t v} ht hv i => (J _ _).mul_mem (ht i)
    ((Block.action_mem (MonoidAlgebra.of A G) (EL _ _) t.right (v.left i)).mpr (hv i))
  inv_mem' := fun {t} ht i =>
    (Block.action_mem (MonoidAlgebra.of A G) (EL _ _) t.right⁻¹ (t.left i)⁻¹).mpr
      ((J _ _).inv_mem (ht i))

theorem port_mem (g : G) (j : I) : originalPort A g j ∈ chartEL A G D I := by
  have outer_mem (u : G) : inr u ∈ chartEL A G D I := fun _ => (J _ _).one_mem
  have inner_mem : inl (originalMark A G D j) ∈ chartEL A G D I := by
    intro i
    change originalMark A G D j i ∈ J _ _
    rw [originalMark,Pi.mulSingle_apply]
    split
    · exact Block.center_mem _ _
    · exact (J _ _).one_mem
  exact (chartEL A G D I).mul_mem ((chartEL A G D I).mul_mem (outer_mem _) inner_mem)
    (outer_mem _)

end Bits
end LinearTest.Tag
