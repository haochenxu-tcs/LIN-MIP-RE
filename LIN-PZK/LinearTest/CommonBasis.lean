import LinearTest.SchmidtBasis
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# A single index set for both Schmidt bases

For a rectangular coefficient matrix, retain the original Alice coordinates
in the first part of the second summand and Bob coordinates in the first
summand. The isometry of left singular vectors is extended by a self-adjoint
block unitary. This avoids a choice of orthonormal complement.
-/

noncomputable section
namespace LinearTest.CommonBasis

open Matrix
open scoped Matrix

abbrev W (m n : Type) := n ⊕ (m ⊕ n)

variable {m n : Type}

/-- The original coefficients, extended by zero to a common square matrix. -/
def pad (D : Matrix m n ℂ) : Matrix (W m n) (W m n) ℂ :=
  fromBlocks 0 0 (fromRows D (0 : Matrix n n ℂ)) 0

@[simp] theorem pad_entry (D : Matrix m n ℂ) (i : m) (j : n) :
    pad D (.inr (.inl i)) (.inl j) = D i j := rfl

@[simp] theorem pad_inl (D : Matrix m n ℂ) (i : n) (j : W m n) :
    pad D (.inl i) j = 0 := by cases j <;> rfl

@[simp] theorem pad_inr_inr (D : Matrix m n ℂ) (i : n) (j : W m n) :
    pad D (.inr (.inr i)) j = 0 := by cases j <;> rfl

@[simp] theorem pad_col (D : Matrix m n ℂ) (i : W m n) (j : m ⊕ n) :
    pad D i (.inr j) = 0 := by cases i <;> rfl

def extend (m : Type) (d : n → ℝ) : W m n → ℝ :=
  Sum.elim d (fun _ => 0)

theorem extend_nonneg (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) (i : W m n) :
    0 ≤ extend m d i := by
  rcases i with i | i
  · exact hd i
  · exact le_rfl

variable [Fintype m] [Fintype n]

theorem extend_mass (d : n → ℝ) :
    ∑ i, extend m d i ^ 2 = ∑ j, d j ^ 2 := by
  simp [Fintype.sum_sum_type, extend]

variable [DecidableEq m] [DecidableEq n]

def left (L : Matrix (m ⊕ n) n ℂ) : Matrix (W m n) (W m n) ℂ :=
  fromBlocks 0 Lᴴ L (1 - L * Lᴴ)

def right (m : Type) [DecidableEq m] (R : Matrix n n ℂ) : Matrix (W m n) (W m n) ℂ :=
  fromBlocks R 0 0 1

omit [Fintype m] in
theorem left_hermitian (L : Matrix (m ⊕ n) n ℂ) : (left L)ᴴ = left L := by
  simp only [left, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose,
    conjTranspose_sub, conjTranspose_one, conjTranspose_mul]

theorem left_unitary (L : Matrix (m ⊕ n) n ℂ) (hL : Lᴴ * L = 1) :
    (left L)ᴴ * left L = 1 := by
  have h₁ : Lᴴ * (1 - L * Lᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hL, Matrix.one_mul, sub_self]
  have h₂ : (1 - L * Lᴴ) * L = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hL, Matrix.mul_one, sub_self]
  have h₃ : (1 - L * Lᴴ) * (1 - L * Lᴴ) = 1 - L * Lᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h₂, Matrix.zero_mul, sub_zero]
  rw [left_hermitian, left, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hL, h₁, h₂, h₃,
    add_sub_cancel, fromBlocks_one]

theorem right_unitary (R : Matrix n n ℂ) (hR : Rᴴ * R = 1) :
    (right m R)ᴴ * right m R = 1 := by
  rw [right, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, conjTranspose_one, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, add_zero, zero_add, hR, fromBlocks_one]

omit [Fintype m] [Fintype n] in
theorem extend_diagonal (d : n → ℝ) :
    diagonal (fun i => (extend m d i : ℂ)) =
      fromBlocks (diagonal (fun j => (d j : ℂ))) 0 0 (0 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [diagonal, extend]

theorem reconstruct (D : Matrix m n ℂ) (d : n → ℝ) (L : Matrix (m ⊕ n) n ℂ)
    (R : Matrix n n ℂ)
    (h : L * diagonal (fun i => (d i : ℂ)) * Rᴴ = fromRows D (0 : Matrix n n ℂ)) :
    left L * diagonal (fun i => (extend m d i : ℂ)) * (right m R)ᴴ = pad D := by
  rw [left, right, extend_diagonal, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h, pad]

/-- Unitaries in a common dimension, with all additional Schmidt values zero. -/
theorem decompose (D : Matrix m n ℂ) :
    ∃ d : W m n → ℝ, ∃ U V : Matrix (W m n) (W m n) ℂ,
      (∀ i, 0 ≤ d i) ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      U * diagonal (fun i => (d i : ℂ)) * Vᴴ = pad D ∧
      ∑ i, d i ^ 2 = ∑ i, ∑ j, ‖D i j‖ ^ 2 := by
  obtain ⟨d,L,R,hd,hL,hR,h,hm⟩ := SchmidtBasis.decompose D
  have hu := left_unitary L hL
  have hv := right_unitary (m := m) R hR
  exact ⟨extend m d, left L, right m R, extend_nonneg d hd,
    hu, Matrix.mul_eq_one_comm.mp hu, hv, Matrix.mul_eq_one_comm.mp hv,
    reconstruct D d L R h, (extend_mass (m := m) d).trans hm⟩

theorem decompose_unitary (D : Matrix m n ℂ) :
    ∃ d : W m n → ℝ, ∃ U V : Matrix.unitaryGroup (W m n) ℂ,
      (∀ i, 0 ≤ d i) ∧ U.val * diagonal (fun i => (d i : ℂ)) * V.valᴴ = pad D ∧
      ∑ i, d i ^ 2 = ∑ i, ∑ j, ‖D i j‖ ^ 2 := by
  obtain ⟨d,U,V,hd,hU,hU',hV,hV',h,hm⟩ := decompose D
  exact ⟨d, ⟨U, hU, hU'⟩, ⟨V, hV, hV'⟩, hd, h, hm⟩

/-- Alice's original indices occupy the middle summand. -/
def alice (m n : Type) [DecidableEq m] : Matrix (W m n) m ℂ :=
  fromRows 0 (fromRows 1 0)

/-- Bob's original indices occupy the first summand. -/
def bob (m n : Type) [DecidableEq n] : Matrix (W m n) n ℂ :=
  fromRows 1 0

omit [DecidableEq n] in
theorem alice_iso : (alice m n)ᴴ * alice m n = 1 := by
  simp only [alice, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_one, conjTranspose_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]

omit [DecidableEq m] in
theorem bob_iso : (bob m n)ᴴ * bob m n = 1 := by
  simp only [bob, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_one, conjTranspose_zero, Matrix.zero_mul, Matrix.one_mul, add_zero]

theorem embed (D : Matrix m n ℂ) : alice m n * D * (bob m n)ᵀ = pad D := by
  rw [alice, bob, fromRows_mul, transpose_fromRows, fromRows_mul_fromCols, fromRows_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, transpose_one,
    transpose_zero, pad]

/-- Simultaneously map the two original spaces into common Schmidt coordinates.
Bob's isometry involves a transpose because a local operator B acts on the
coefficient matrix by right multiplication by Bᵀ. -/
theorem into_diagonal (D : Matrix m n ℂ) :
    ∃ d : W m n → ℝ, ∃ L : Matrix (W m n) m ℂ, ∃ R : Matrix (W m n) n ℂ,
      (∀ i, 0 ≤ d i) ∧ Lᴴ * L = 1 ∧ Rᴴ * R = 1 ∧
      L * D * Rᵀ = diagonal (fun i => (d i : ℂ)) ∧
      ∑ i, d i ^ 2 = ∑ i, ∑ j, ‖D i j‖ ^ 2 := by
  obtain ⟨d,U,V,hd,hU,hU',hV,hV',h,hm⟩ := decompose D
  refine ⟨d,Uᴴ * alice m n,Vᵀ * bob m n,hd,?_,?_,?_,hm⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc (alice m n)ᴴ U Uᴴ, hU', Matrix.mul_one, alice_iso]
  · have ht : Vᵀᴴ * Vᵀ = 1 := by
      change Vᴴᵀ * Vᵀ = 1
      rw [← transpose_mul, hV', transpose_one]
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (bob m n)ᴴ,
      ht, Matrix.mul_one, bob_iso]
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc Uᴴ, Matrix.mul_assoc Uᴴ,
      ← Matrix.mul_assoc (alice m n * D), embed, ← h, Matrix.mul_assoc _ Vᴴ,
      hV, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul]

end LinearTest.CommonBasis
