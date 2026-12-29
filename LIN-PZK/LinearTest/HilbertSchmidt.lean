import LinearTest.Distance
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-! Normalized Hilbert–Schmidt distance for the group calculations in §§2–3. -/
noncomputable section
namespace LinearTest.HS
open Matrix
open scoped Matrix ComplexConjugate
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m n : Type*} [Fintype m] [Fintype n]

theorem sq_entries (A : Matrix m n ℂ) : ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem sq_trace (A : Matrix m n ℂ) : ‖A‖^2 = (Aᴴ * A).trace.re := by
  rw [sq_entries, Finset.sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem left [DecidableEq m] (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    ‖U.val * A‖ = ‖A‖ := by
  have h : U.valᴴ * U.val = 1 := U.property.1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_trace, sq_trace, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, h, Matrix.one_mul]

theorem right [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) (A : Matrix m n ℂ) :
    ‖A * U.val‖ = ‖A‖ := by
  have h : U.val * U.valᴴ = 1 := U.property.2
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_trace, sq_trace, conjTranspose_mul,
    ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem isometry {V : Matrix m n ℂ} [DecidableEq n] (hV : Vᴴ * V = 1)
    (A : Matrix n n ℂ) : ‖V * A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_trace, sq_trace, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]

variable [DecidableEq n]

def dist₂ (U W : Matrix.unitaryGroup n ℂ) : ℝ :=
  ‖U.val - W.val‖ / Real.sqrt (Fintype.card n)

theorem normalized (U W : Matrix.unitaryGroup n ℂ) :
    dist₂ U W ^ 2 = ((U.val - W.val)ᴴ * (U.val - W.val)).trace.re / Fintype.card n := by
  rw [dist₂, div_pow, Real.sq_sqrt (by positivity), sq_trace]

theorem invariant : BiInvariant (dist₂ (n := n)) where
  self x := by simp [dist₂]
  symm x y := by rw [dist₂, dist₂, norm_sub_rev]
  triangle x y z := by
    unfold dist₂
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    simpa only [dist_eq_norm] using dist_triangle x.val y.val z.val
  left a x y := by
    change ‖a.val * x.val - a.val * y.val‖ / _ = _
    rw [← mul_sub, left, dist₂]
  right a x y := by
    change ‖x.val * a.val - y.val * a.val‖ / _ = _
    rw [← sub_mul, right, dist₂]

end LinearTest.HS
