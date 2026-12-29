import LinearTest.HilbertSchmidt
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular dilation for the correction of external representations (P G.1)

Right translations of the row label give the left regular representation
in coordinates indexed by the inverse of the manuscript's label.  The
intertwining defect at h is the mean multiplication defect with h in
the second position.
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Finset
open scoped Matrix BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {F n : Type} [Group F] [Fintype F] [Fintype n] [DecidableEq n]

section Shift
variable [DecidableEq F]

private def shift (n : Type) [DecidableEq n] (h : F) : Matrix (F × n) (F × n) ℂ :=
  fun i j => if (i.1 * h, i.2) = j then 1 else 0

private theorem shift_apply {X : Type} (h : F) (M : Matrix (F × n) X ℂ)
    (i : F × n) (j : X) : (shift n h * M) i j = M (i.1 * h, i.2) j := by
  simp [Matrix.mul_apply, shift, ite_mul]

omit [Fintype F] [Fintype n] in
private theorem shift_one : shift n (1 : F) = 1 := by
  ext i j
  simp [shift, Matrix.one_apply]

private theorem shift_mul (g h : F) : shift n (g * h) = shift n g * shift n h := by
  ext i j
  rw [shift_apply]
  simp only [shift, mul_assoc]

omit [Fintype F] [Fintype n] in
private theorem shift_star (h : F) : (shift n h)ᴴ = shift n h⁻¹ := by
  ext ⟨g,i⟩ ⟨k,j⟩
  simp [shift, eq_comm (a := j), mul_inv_eq_iff_eq_mul, eq_comm (a := g)]

/-- Exact regular representation, with multiplicity the original dimension. -/
def regular (n : Type) [Fintype n] [DecidableEq n] : F →* unitaryGroup (F × n) ℂ where
  toFun h := ⟨shift n h, by
    change (shift n h)ᴴ * shift n h = 1
    rw [shift_star, ← shift_mul, inv_mul_cancel, shift_one], by
    change shift n h * (shift n h)ᴴ = 1
    rw [shift_star, ← shift_mul, mul_inv_cancel, shift_one]⟩
  map_one' := Subtype.ext shift_one
  map_mul' g h := Subtype.ext (shift_mul g h)
end Shift

private def scale (F : Type) [Fintype F] : ℝ :=
  (Real.sqrt (Fintype.card F : ℝ))⁻¹

omit [Group F] in
private theorem scale_sq : scale F ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  rw [scale, inv_pow, Real.sq_sqrt (by positivity)]

/-- Stack the matrices as a normalized block column. -/
def column (U : F → unitaryGroup n ℂ) : Matrix (F × n) n ℂ :=
  fun i j => (scale F : ℂ) * (U i.1).val i.2 j

theorem column_isometry (U : F → unitaryGroup n ℂ) : (column U)ᴴ * column U = 1 := by
  have hp : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : (scale F : ℂ) ^ 2 = (Fintype.card F : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, scale_sq, Complex.ofReal_inv, Complex.ofReal_natCast]
  have h (i j : n) (t : F) :
      (∑ k, star (column U (t,k) i) * column U (t,k) j) =
        (Fintype.card F : ℂ)⁻¹ * (1 : Matrix n n ℂ) i j := by
    have hu : (U t).valᴴ * (U t).val = 1 := (U t).property.1
    rw [← hs, ← hu, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [column, map_mul, Complex.star_def, Complex.conj_ofReal, conjTranspose_apply]
    ring
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, h, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hp, one_mul]

theorem regular_defect [DecidableEq F] (U : F → unitaryGroup n ℂ) (h : F) :
    ‖(regular n h).val * column U - column U * (U h).val‖^2 =
      𝔼 k, ‖(U (k*h)).val - (U k).val * (U h).val‖^2 := by
  have hd (k : F) (i j : n) :
      ((regular n h).val * column U - column U * (U h).val) (k,i) j =
        (scale F : ℂ) * ((U (k*h)).val - (U k).val * (U h).val) i j := by
    change (shift n h * column U - column U * (U h).val) (k,i) j = _
    rw [sub_apply, shift_apply, sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [column, mul_sub, mul_sum, mul_assoc]
  have hs : 0 ≤ scale F := by unfold scale; positivity
  rw [HS.sq_entries, Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, mul_pow,
    scale_sq, ← mul_sum, HS.sq_entries, div_eq_inv_mul]

/-- The regular dilation has the same mean squared defect as the input map. -/
theorem regular_dilation (U : F → unitaryGroup n ℂ) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
      (π : F →* unitaryGroup m ℂ) (V : Matrix m n ℂ),
      Vᴴ * V = 1 ∧ (𝔼 h, ‖(π h).val * V - V * (U h).val‖^2) =
        (𝔼 h, 𝔼 k, ‖(U (h*k)).val - (U h).val * (U k).val‖^2) := by
  classical
  refine ⟨F × n, inferInstance, inferInstance, regular n, column U, column_isometry U, ?_⟩
  simp only [regular_defect]
  rw [expect_comm]

end LinearTest.Correction
