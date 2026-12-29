import Advance.LineAnchor
import Advance.LineAdjust

/-! # Exact matrix units from the anchor isometries -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}

variable {E : I → Matrix n n ℂ} {t : Finset I} {r : I → I → Prop}
  {o : I → I} {U W : I → Matrix n n ℂ}


open scoped Classical in
def unitBlock (r : I → I → Prop) (U : I → Matrix n n ℂ) (i j : I) :=
  if r i j then U i * (U j)ᴴ else 0

namespace Anchored
variable {i j k : I}

omit [DecidableEq n] [Fintype I] in
theorem block_eq (hi : r i j) (U : I → Matrix n n ℂ) :
    unitBlock r U i j = U i * (U j)ᴴ := by rw [unitBlock,if_pos hi]

omit [DecidableEq n] [Fintype I] in
theorem block_zero (hi : ¬r i j) (U : I → Matrix n n ℂ) :
    unitBlock r U i j = 0 := by rw [unitBlock,if_neg hi]

omit [DecidableEq n] [Fintype I] in
theorem block_left (h : Anchored E t F ρ r o U)
    (hret : ∀ i j, r i j → i ∈ t ∧ j ∈ t) (i j : I) :
    E i * unitBlock r U i j = unitBlock r U i j := by
  by_cases hij : r i j
  · rw [block_eq hij,← Matrix.mul_assoc,h.left _ (hret _ _ hij).1]
  · rw [block_zero hij,Matrix.mul_zero]

omit [DecidableEq n] [Fintype I] in
theorem block_right (h : Anchored E t F ρ r o U)
    (hE : ∀ i, Projection (E i))
    (hret : ∀ i j, r i j → i ∈ t ∧ j ∈ t) (i j : I) :
    unitBlock r U i j * E j = unitBlock r U i j := by
  by_cases hij : r i j
  · have h' : (U j)ᴴ*E j=(U j)ᴴ := by
      simpa only [conjTranspose_mul,(hE j).herm] using
        congrArg conjTranspose (h.left _ (hret _ _ hij).2)
    rw [block_eq hij,Matrix.mul_assoc,h']
  · rw [block_zero hij,Matrix.zero_mul]

omit [DecidableEq n] [Fintype I] in
theorem block_adjoint (hs : ∀ i j, r i j → r j i) (U : I → Matrix n n ℂ) (i j : I) :
    (unitBlock r U i j)ᴴ = unitBlock r U j i := by
  by_cases hij : r i j
  · rw [block_eq hij,block_eq (hs i j hij),conjTranspose_mul,conjTranspose_conjTranspose]
  · rw [block_zero hij,block_zero (fun hj => hij (hs j i hj)),conjTranspose_zero]

omit [DecidableEq n] [Fintype I] in
theorem block_mul (h : Anchored E t F ρ r o U)
    (hret : ∀ i j, r i j → i ∈ t ∧ j ∈ t)
    (ht : ∀ i j k, r i j → r j k → r i k)
    (hi : r i j) (hj : r j k) :
    unitBlock r U i j * unitBlock r U j k = unitBlock r U i k := by
  rw [block_eq hi,block_eq hj,block_eq (ht _ _ _ hi hj),
    ← Matrix.mul_assoc,Matrix.mul_assoc (U i),h.initial _ (hret _ _ hi).2,
    ← h.same _ _ hi,h.right _ (hret _ _ hi).1]

omit [Fintype I] in
theorem block_square (h : Anchored E t F ρ r o U)
    (hE : ∀ i, Projection (E i))
    (hret : ∀ i j, r i j → i ∈ t ∧ j ∈ t) (hi : r i j) :
    ‖unitBlock r U i j‖^2 = (E (o i)).trace.re := by
  obtain ⟨hi',hj'⟩ := hret i j hi
  have ht := overlap_lower (hE (o i)) (X:=(U i)ᴴ) (Z:=(U j)ᴴ)
    (by rw [conjTranspose_conjTranspose,h.initial _ hi'])
    (by rw [conjTranspose_conjTranspose,h.initial _ hj',h.same _ _ hi])
  rw [block_eq hi]
  rwa [conjTranspose_conjTranspose] at ht

omit [Fintype I] in
theorem block_edit (v : J → unitaryGroup n ℂ) (b : ℕ)
    (h : Anchored E t (lazyMatrix v ^ b) ρ r o U) (hE : ∀ i, Projection (E i))
    (hret : ∀ i j, r i j → i ∈ t ∧ j ∈ t) (hi : r i j) :
    ‖(lazyMatrix v ^ b) (unitBlock r U i j)-unitBlock r U i j‖^2 ≤
      288*ρ*‖unitBlock r U i j‖^2 := by
  obtain ⟨hi',hj'⟩ := hret _ _ hi
  rw [h.block_square hE hret hi,block_eq hi]
  exact product_displacement v b
    (by rw [h.initial i hi'];exact hE _) (by rw [h.initial j hj'];exact hE _)
    (h.small _ hi') (by rw [h.same _ _ hi];exact h.small _ hj')

end Anchored
end LinearTest.Internal.Improvement
