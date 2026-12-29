import LinearTest.Rounding
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Polar completion for the corrected action (P G.1)

For a contraction X, diagonalize Xᴴ X, normalize its nonzero singular
columns, and add precisely one new row for each zero column. The additional
summand carries the trivial action. Both the number of these rows and the
squared movement are bounded by tr(1 − Xᴴ X).
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m d n z : Type} [Fintype m] [Fintype d] [Fintype n] [DecidableEq n]

omit [Fintype d] [Fintype n] [DecidableEq n] in
theorem star_rows (A : Matrix d n ℂ) (B : Matrix z n ℂ) :
    (fromRows A B)ᴴ = fromCols Aᴴ Bᴴ := by
  ext i (j | j) <;> rfl

omit [Fintype n] [DecidableEq n] in
private theorem col_norm (A : Matrix m n ℂ) (i : n) :
    ((Aᴴ * A) i i).re = ∑ j, ‖A j i‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private def scal (s : n → ℝ) := diagonal (fun i => (s i : ℂ)⁻¹)

omit [Fintype n] in
private theorem scal_star (s : n → ℝ) : (scal s)ᴴ = scal s := by
  rw [scal, diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  simp [Complex.star_def]

private theorem normalized_columns {A : Matrix d n ℂ} {s : n → ℝ}
    (hA : Aᴴ * A = diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ))) :
    ∃ L : Matrix (d ⊕ {i // s i = 0}) n ℂ, Lᴴ * L = 1 ∧
      L * diagonal (fun i => (s i : ℂ)) = fromRows A 0 := by
  let p := fun i => s i = 0
  refine ⟨fromRows (A * scal s) (Rounding.incl p)ᴴ, ?_, ?_⟩
  · rw [star_rows, fromCols_mul_fromRows, conjTranspose_mul, scal_star,
      conjTranspose_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_assoc _ Aᴴ,
      hA, Rounding.incl_projection]
    unfold scal p
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j
    by_cases he : i = j
    · subst j
      rw [Matrix.add_apply, diagonal_apply_eq, diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hi : s i = 0
      · simp [hi]
      · rw [if_neg hi, Complex.ofReal_pow]
        have hv := Complex.ofReal_ne_zero.mpr hi
        simp [sq, ← mul_assoc, hv]
    · simp [diagonal_apply_ne _ he, Matrix.one_apply_ne he]
  · rw [fromRows_mul, fromRows_ext_iff]
    constructor
    · ext i j
      rw [Matrix.mul_diagonal, scal, Matrix.mul_diagonal]
      by_cases hj : s j = 0
      · have he := col_norm A j
        rw [hA, diagonal_apply_eq, Complex.ofReal_re, hj, zero_pow (by decide : 2 ≠ 0)] at he
        have hz := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp he.symm i (mem_univ _)
        simp [hj, norm_eq_zero.mp (sq_eq_zero_iff.mp hz)]
      · rw [mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hj), mul_one]
    · ext i j
      rw [Matrix.mul_diagonal, conjTranspose_apply]
      have hi : s i.val = 0 := i.property
      by_cases he : j = i.val
      · simp [he, hi]
      · simp [Rounding.incl, he]

private theorem polar_error (s : n → ℝ) (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ^ 2 ≤ 1) :
    ‖(1 : Matrix n n ℂ) - diagonal (fun i => (s i : ℂ))‖ ^ 2 ≤ ∑ i, (1 - s i ^ 2) := by
  have he : (1 : Matrix n n ℂ) - diagonal (fun i => (s i : ℂ)) =
      diagonal (fun i => ((1 - s i : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, ← diagonal_sub, diagonal_one]
  rw [he, HS.sq_entries]
  refine sum_le_sum fun i _ => ?_
  rw [sum_eq_single i]
  · rw [diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hs' : s i ≤ 1 := by nlinarith [hu i]
    nlinarith [mul_nonneg (hs i) (sub_nonneg.mpr hs')]
  · intro j _ hj
    simp [diagonal_apply_ne _ (Ne.symm hj)]
  · simp

/-- The partial polar isometry completed on a new trivial summand indexed by
the null singular vectors. Both bounds are in unnormalized units. -/
theorem polar_completion (X : Matrix d n ℂ) (C : Matrix m n ℂ)
    (hC : Cᴴ * C = 1 - Xᴴ * X) :
    ∃ (z : Type) (_ : Fintype z) (_ : DecidableEq z) (T : Matrix (d ⊕ z) n ℂ),
      Tᴴ * T = 1 ∧ (Fintype.card z : ℝ) ≤ ‖C‖^2 ∧
        ‖T - fromRows X 0‖^2 ≤ ‖C‖^2 := by
  let hp := posSemidef_conjTranspose_mul_self X
  let R := hp.isHermitian.eigenvectorUnitary
  let s := fun i => Real.sqrt (hp.isHermitian.eigenvalues i)
  have hs (i : n) : s i ^ 2 = hp.isHermitian.eigenvalues i :=
    Real.sq_sqrt (hp.eigenvalues_nonneg i)
  have hg : (X * R.val)ᴴ * (X * R.val) =
      diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Xᴴ]
    simp only [hs]
    exact hp.isHermitian.star_mul_self_mul_eq_diagonal
  have hr : R.valᴴ * R.val = 1 := R.property.1
  have hr' : R.val * R.valᴴ = 1 := R.property.2
  have hdef : (C * R.val)ᴴ * (C * R.val) =
      diagonal (fun i => ((1 - s i ^ 2 : ℝ) : ℂ)) := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Cᴴ, hC, Matrix.mul_sub,
      Matrix.mul_one, Matrix.sub_mul, hr]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, ← diagonal_sub, diagonal_one]
    rw [← hg, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hu (i : n) : s i ^ 2 ≤ 1 := by
    have h := col_norm (C * R.val) i
    rw [hdef, diagonal_apply_eq, Complex.ofReal_re] at h
    exact sub_nonneg.mp (h.symm ▸ sum_nonneg (fun _ _ => sq_nonneg _))
  have he : ‖C‖ ^ 2 = ∑ i, (1 - s i ^ 2) := by
    rw [← HS.right R C, HS.sq_trace, hdef, trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
  obtain ⟨L, hl, hl'⟩ := normalized_columns hg
  refine ⟨{i // s i = 0}, inferInstance, inferInstance, L * R.valᴴ, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul, hr']
  · rw [he]
    have hcard : (Fintype.card {i // s i = 0} : ℝ) =
        ∑ i, if s i = 0 then (1 : ℝ) else 0 := by
      simp [Fintype.card_subtype, ← sum_filter]
    rw [hcard]
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      simp [hi]
    · exact sub_nonneg.mpr (hu i)
  · rw [he, ← HS.right R, Matrix.sub_mul, Matrix.mul_assoc, hr, Matrix.mul_one,
      fromRows_mul, Matrix.zero_mul, ← hl']
    have heq : L - L * diagonal (fun i => (s i : ℂ)) =
        L * (1 - diagonal (fun i => (s i : ℂ))) := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [heq, HS.isometry hl]
    exact polar_error s (fun i => Real.sqrt_nonneg _) hu

end LinearTest.Correction
