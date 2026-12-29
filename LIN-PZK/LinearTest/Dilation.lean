import LinearTest.Operator
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Simultaneous projective dilation of finite POVMs

The embedding of the original space is always the first summand. A common
finite label set Y may be used for the auxiliary summand, even when the
answer alphabet X varies with the question. Entries outside the image of
the label embedding are assigned a fixed answer.
-/

noncomputable section
namespace LinearTest.Game

open Matrix

variable {D X Y E : Type} [Fintype D] [DecidableEq D] [Fintype X]
    [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

namespace Dilation

/-- Reflection interchanging the first summand with its isometric image. -/
def swap (W : Matrix E D ℂ) : Matrix (D ⊕ E) (D ⊕ E) ℂ :=
  fromBlocks 0 Wᴴ W (1 - W * Wᴴ)

theorem swap_reflection {W : Matrix E D ℂ} (hW : Wᴴ * W = 1) :
    Measurement.Reflection (swap W) := by
  have ha : (1 - W * Wᴴ) * W = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one, sub_self]
  have hb : Wᴴ * (1 - W * Wᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul, sub_self]
  have hc : (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ha, Matrix.zero_mul, sub_zero]
  constructor
  · simp only [swap, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_sub,
      conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [swap, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, hW, ha, hb, hc, zero_add, add_zero,
      add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, add_sub_assoc]
    exact fromBlocks_one

/-- A projective measurement of the classical label of a coordinate. -/
def mask [DecidableEq X] (label : E → X) (x : X) : Matrix E E ℂ :=
  diagonal fun i => if label i = x then 1 else 0

theorem mask_pvm [DecidableEq X] (label : E → X) : Measurement.PVM (mask label) := by
  constructor
  · intro x
    ext i j
    by_cases hij : i = j
    · subst j
      simp [mask]
    · simp [mask, diagonal_apply, hij, Ne.symm hij]
  · intro x
    rw [mask, diagonal_mul_diagonal]
    ext i j
    by_cases h : label i = x <;> simp [diagonal_apply, h]
  · intro x y hxy
    rw [mask, mask, diagonal_mul_diagonal]
    ext i j
    by_cases hx : label i = x
    · have hy : label i ≠ y := hx ▸ hxy
      simp [diagonal_apply, hy]
    · simp [diagonal_apply, hx]
  · ext i j
    by_cases hij : i = j
    · subst j; simp [Matrix.sum_apply, mask]
    · simp [Matrix.sum_apply, mask, diagonal_apply, Matrix.one_apply, hij]

theorem conjugate {U : Matrix E E ℂ} {T : X → Matrix E E ℂ}
    (hu : Measurement.Reflection U) (ht : Measurement.PVM T) :
    Measurement.PVM (fun x => U * T x * U) := by
  have transfer (a b : X) :
      U * T a * U * (U * T b * U) = U * (T a * T b) * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U U, hu.sq, Matrix.one_mul]
  constructor
  · intro a
    rw [conjTranspose_mul, conjTranspose_mul, hu.herm, ht.herm, Matrix.mul_assoc]
  · intro a; rw [transfer, ht.idem]
  · intro a b hab; rw [transfer, ht.orth a b hab, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← Finset.sum_mul, ← Finset.mul_sum, ht.total, Matrix.mul_one, hu.sq]

variable (x₀ : X) (e : X ↪ Y) (L : X → Matrix D D ℂ)

/-- Decode the extra labels, sending every unused coordinate to x₀. -/
def decode (x₀ : X) (e : X ↪ Y) (y : Y) : X :=
  @dite X (y ∈ Set.range e) (Classical.propDecidable _) (fun h => h.choose) (fun _ => x₀)

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem decode_image (x : X) : decode x₀ e (e x) = x := by
  have h : e x ∈ Set.range e := ⟨x, rfl⟩
  simp only [decode, dif_pos h]
  exact e.injective h.choose_spec

/-- The block column of Gram factors, extended by zero on unused coordinates. -/
def column (x₀ : X) (e : X ↪ Y) (L : X → Matrix D D ℂ) :
    Matrix (Y × D) D ℂ := fun p i =>
  if e (decode x₀ e p.1) = p.1 then L (decode x₀ e p.1) p.2 i else 0

omit [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y] in
theorem column_image (x : X) (i j : D) :
    column x₀ e L (e x, i) j = L x i j := by simp [column, decode_image]

omit [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y] in
theorem column_outside (y : Y) (hy : y ∉ Set.range e) (i j : D) :
    column x₀ e L (y, i) j = 0 := by
  have h : e (decode x₀ e y) ≠ y := fun he => hy ⟨_, he⟩
  simp [column, h]

theorem column_isometry (h : ∑ x, (L x)ᴴ * L x = 1) :
    (column x₀ e L)ᴴ * column x₀ e L = 1 := by
  ext i j
  rw [← h, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro y hy
    simp only [column_outside x₀ e L y hy, mul_zero, Finset.sum_const_zero]
  · intro x
    simp only [Matrix.mul_apply, conjTranspose_apply, column_image]

def label (x₀ : X) (e : X ↪ Y) : D ⊕ (Y × D) → X
  | .inl _ => x₀
  | .inr p => decode x₀ e p.1

omit [DecidableEq D] in
theorem block_sum [DecidableEq X] (x : X) (i j : D) :
    (∑ p : Y × D, star (column x₀ e L p i) *
      (if decode x₀ e p.1 = x then (1 : ℂ) else 0) * column x₀ e L p j) =
      ((L x)ᴴ * L x) i j := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (e x)]
  · simp only [decode_image, if_true, mul_one, column_image, Matrix.mul_apply, conjTranspose_apply]
  · intro y _ hy
    by_cases h : y ∈ Set.range e
    · rcases h with ⟨z, rfl⟩
      have hn : z ≠ x := fun he => hy (congrArg e he)
      simp [decode_image, hn]
    · simp [column_outside x₀ e L y h]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem compression [DecidableEq X] (x : X) (i j : D) :
    (swap (column x₀ e L) * mask (label (D := D) x₀ e) x * swap (column x₀ e L))
      (.inl i) (.inl j) = ((L x)ᴴ * L x) i j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [mask, Matrix.mul_diagonal, swap, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, conjTranspose_apply, label]
  exact block_sum x₀ e L x i j

end Dilation

open Dilation

/-- Naimark dilation with a common enlargement indexed by Y. All outcomes
are still labelled in X. In particular this works simultaneously across
questions of different answer arities. -/
theorem dilateInto (P : POVM D X) (x₀ : X) (e : X ↪ Y) :
    ∃ Q : X → Matrix (D ⊕ (Y × D)) (D ⊕ (Y × D)) ℂ,
      Measurement.PVM Q ∧ ∀ x i j, Q x (.inl i) (.inl j) = P.effect x i j := by
  classical
  choose L hL using fun x => posSemidef_iff_eq_transpose_mul_self.mp (P.positive x)
  have h : ∑ x, (L x)ᴴ * L x = 1 := by
    simp only [← hL, P.complete]
  let U := Dilation.swap (column x₀ e L)
  refine ⟨fun x => U * mask (label (D := D) x₀ e) x * U,
    conjugate (swap_reflection (column_isometry x₀ e L h)) (mask_pvm _), ?_⟩
  intro x i j
  rw [hL]
  exact compression x₀ e L x i j

theorem dilate [DecidableEq X] (P : POVM D X) (x₀ : X) :
    ∃ Q : X → Matrix (D ⊕ (X × D)) (D ⊕ (X × D)) ℂ,
      Measurement.PVM Q ∧ ∀ x i j, Q x (.inl i) (.inl j) = P.effect x i j :=
  dilateInto P x₀ (Function.Embedding.refl X)

end LinearTest.Game
