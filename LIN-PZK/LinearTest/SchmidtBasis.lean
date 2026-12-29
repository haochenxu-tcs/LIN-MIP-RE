import LinearTest.HilbertSchmidt
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Rectangular Schmidt decomposition with explicit padding

Given D, diagonalize DᴴD on the right. Each nonzero resulting column
is normalized on the left. A null column is replaced by its own basis
vector in a new summand, so no full-rank assumption is needed.
-/
noncomputable section
namespace LinearTest.SchmidtBasis
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq n] in
theorem star_rows (A : Matrix m n ℂ) (B : Matrix n n ℂ) :
    (fromRows A B)ᴴ = fromCols Aᴴ Bᴴ := by
  ext i (j | j) <;> rfl

omit [Fintype n] in
private theorem null_column {C : Matrix m n ℂ} {d : n → ℝ}
    (hc : Cᴴ * C = diagonal (fun i => (((d i)^2 : ℝ) : ℂ)))
    {j : n} (hj : d j = 0) (i : m) : C i j = 0 := by
  have h := congrArg (fun A : Matrix n n ℂ => (A j j).re) hc
  change ((Cᴴ * C) j j).re = _ at h
  rw [Matrix.mul_apply, Complex.re_sum] at h
  have hz : ∑ k, ‖C k j‖^2 = 0 := by
    simp only [conjTranspose_apply, Complex.star_def, diagonal_apply_eq, hj,
      zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, Complex.zero_re] at h
    rw [← h]
    apply sum_congr rfl
    intro k _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have he := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz i (mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

private def scale (d : n → ℝ) := diagonal (fun i => ((d i : ℂ)⁻¹))
private def filler (d : n → ℝ) := diagonal (fun i => if d i = 0 then (1 : ℂ) else 0)

omit [Fintype n] in
private theorem scale_star (d : n → ℝ) : (scale d)ᴴ = scale d := by
  rw [scale, diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  simp [Complex.star_def]

omit [Fintype n] in
private theorem filler_star (d : n → ℝ) : (filler d)ᴴ = filler d := by
  rw [filler, diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  by_cases hi : d i = 0 <;> simp [hi]

/-- Complete the normalized columns by orthogonal vectors on the added rows. -/
private theorem normalize {C : Matrix m n ℂ} {d : n → ℝ}
    (hc : Cᴴ * C = diagonal (fun i => (((d i)^2 : ℝ) : ℂ))) :
    ∃ L : Matrix (m ⊕ n) n ℂ, Lᴴ * L = 1 ∧
      L * diagonal (fun i => (d i : ℂ)) = fromRows C (0 : Matrix n n ℂ) := by
  refine ⟨fromRows (C * scale d) (filler d), ?_, ?_⟩
  · rw [star_rows, fromCols_mul_fromRows, conjTranspose_mul, scale_star, filler_star,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ Cᴴ, hc]
    unfold scale filler
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j
    by_cases he : i = j
    · subst j
      rw [Matrix.add_apply, diagonal_apply_eq, diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hi : d i = 0
      · simp [hi]
      · rw [if_neg hi, Complex.ofReal_pow]
        have hv := Complex.ofReal_ne_zero.mpr hi
        simp [sq, ← mul_assoc, hv]
    · simp [diagonal_apply_ne _ he, Matrix.one_apply_ne he]
  · rw [fromRows_mul, fromRows_ext_iff]
    constructor
    · ext i j
      rw [Matrix.mul_diagonal, scale, Matrix.mul_diagonal]
      by_cases hj : d j = 0
      · simp [hj, null_column hc hj i]
      · rw [mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hj), mul_one]
    · rw [filler, diagonal_mul_diagonal]
      ext i j
      by_cases hi : d i = 0 <;> simp [diagonal_apply, hi]


/-- Schmidt decomposition of any rectangular complex coefficient matrix,
with one extra row for each potentially null singular value. -/
theorem decompose (D : Matrix m n ℂ) :
    ∃ d : n → ℝ, ∃ L : Matrix (m ⊕ n) n ℂ, ∃ R : Matrix n n ℂ,
      (∀ i, 0 ≤ d i) ∧ Lᴴ * L = 1 ∧ Rᴴ * R = 1 ∧
      L * diagonal (fun i => (d i : ℂ)) * Rᴴ = fromRows D (0 : Matrix n n ℂ) ∧
      ∑ i, d i ^ 2 = ∑ i, ∑ j, ‖D i j‖ ^ 2 := by
  have hp := posSemidef_conjTranspose_mul_self D
  let R := hp.isHermitian.eigenvectorUnitary
  let d := fun i => Real.sqrt (hp.isHermitian.eigenvalues i)
  have hd (i : n) : (d i)^2 = hp.isHermitian.eigenvalues i :=
    Real.sq_sqrt (hp.eigenvalues_nonneg i)
  have hg : (D * R.val)ᴴ * (D * R.val) =
      diagonal (fun i => (((d i)^2 : ℝ) : ℂ)) := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Dᴴ]
    simp only [hd]
    exact hp.isHermitian.star_mul_self_mul_eq_diagonal
  obtain ⟨L, hl, hL⟩ := normalize hg
  refine ⟨d, L, R.val, fun i => Real.sqrt_nonneg _, hl, R.property.1, ?_, ?_⟩
  · have hr : R.val * R.valᴴ = 1 := R.property.2
    rw [hL, fromRows_mul, Matrix.mul_assoc, hr, Matrix.mul_one, Matrix.zero_mul]
  · rw [← HS.sq_entries, ← HS.right R D, HS.sq_trace, hg, trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]

end LinearTest.SchmidtBasis
