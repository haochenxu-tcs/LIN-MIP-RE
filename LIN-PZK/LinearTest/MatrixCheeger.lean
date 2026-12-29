import LinearTest.Cheeger
import LinearTest.CheegerWeights
import LinearTest.CheegerComplex

/-!
# Symmetric matrix Cheeger inequality (P Lemma L.1)

The proof uses the finite scalar cut inequality in a spectral basis, then
decomposes an arbitrary complex matrix into its two Hermitian parts.
No complete positivity or representation by unitaries is assumed.
-/

noncomputable section
namespace LinearTest.Cheeger
open Matrix Finset
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

private theorem spectral_sq (U : unitaryGroup n ℂ) (t : n → ℝ)
    {x : Matrix n n ℂ} (hx : x.IsHermitian)
    (he : x = spectral U (fun i => (t i : ℂ))) :
    ‖x‖^2 = ∑ i, t i ^ 2 := by
  rw [HS.sq_trace, hx.eq, he, spectral_mul, spectral_trace, Complex.re_sum]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, sq]

private theorem spectral_form (U : unitaryGroup n ℂ) (t : n → ℝ)
    (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    let X := spectral U (fun i => (t i : ℂ))
    (X * H X).trace.re = ∑ i, t i * (∑ j, weight U H i j * t j) := by
  intro X
  simp only [X, spectral_sum, map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul, Complex.re_sum,
    smul_eq_mul, weight, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

variable [Nonempty n]

theorem matrix_hermitian (h : Channel H) {b : ℝ} (hb : 0 < b)
    (hc : ∀ q : Matrix n n ℂ, q.IsHermitian → q * q = q → 2 * q.rank ≤ Fintype.card n →
      b * q.rank ≤ ((1 - q) * H q).trace.re)
    (x : Matrix n n ℂ) (hx : x.IsHermitian) : b^2 / 2 * variance x ≤ energy H x := by
  let U := hx.eigenvectorUnitary
  let t := hx.eigenvalues
  have he : x = spectral U (fun i => (t i : ℂ)) := hx.spectral_theorem
  have hs := spectral_sq U t hx he
  have ht : ‖x.trace‖^2 = (∑ i, t i)^2 := by
    rw [he, spectral_trace, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hm := scalar_form hb (weight_nonneg U h) (weight_symm U h) (weight_row U h)
    (weight_cut U h hc) t
  rw [variance, hs, ht, energy, Matrix.mul_sub, trace_sub, Complex.sub_re,
    ← HS.sq_trace, hs, hx.eq, he, spectral_form]
  simp only [mul_sub, sum_sub_distrib, ← sq] at hm
  rwa [mul_sub]

/-- The unnormalized matrix inequality. Multiplication by the dimension
cancels the normalized trace factors in both sides of P Lemma L.1. -/
theorem matrix (h : Channel H) {b : ℝ} (hb : 0 < b)
    (hc : ∀ q : Matrix n n ℂ, q.IsHermitian → q * q = q → 2 * q.rank ≤ Fintype.card n →
      b * q.rank ≤ ((1 - q) * H q).trace.re)
    (x : Matrix n n ℂ) :
    b^2 / 2 * ‖x - (x.trace / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)‖^2 ≤
      (xᴴ * (x - H x)).trace.re := by
  rw [← variance_norm]
  exact complex_of_hermitian h (matrix_hermitian h hb hc) x

/-- Normalized trace formulation of P Lemma L.1. -/
theorem normalized (h : Channel H) {b : ℝ} (hb : 0 < b)
    (hc : ∀ q : Matrix n n ℂ, q.IsHermitian → q * q = q → 2 * q.rank ≤ Fintype.card n →
      b * q.rank ≤ ((1 - q) * H q).trace.re)
    (x : Matrix n n ℂ) :
    b^2 / 2 * (‖x - (x.trace / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)‖ /
      Real.sqrt (Fintype.card n))^2 ≤ (xᴴ * (x - H x)).trace.re / Fintype.card n := by
  rw [div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (matrix h hb hc x) (by positivity)

open scoped ComplexOrder

/-- The normalized complex trace comparison. The order on ℂ requires
the difference to be real as well as nonnegative. -/
theorem normalized_trace (h : Channel H) {b : ℝ} (hb : 0 < b)
    (hc : ∀ q : Matrix n n ℂ, q.IsHermitian → q * q = q → 2 * q.rank ≤ Fintype.card n →
      ((b * q.rank : ℝ) : ℂ) ≤ ((1 - q) * H q).trace)
    (x : Matrix n n ℂ) :
    ((b^2 / 2 * (‖x - (x.trace / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)‖ /
      Real.sqrt (Fintype.card n))^2 : ℝ) : ℂ) ≤ (xᴴ * (x - H x)).trace / Fintype.card n := by
  have he : (xᴴ * (x - H x)).trace / Fintype.card n =
      ((energy H x / Fintype.card n : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, energy_trace h]
  rw [he, Complex.real_le_real]
  exact normalized h hb (fun q hq hq' hr => (Complex.le_def.mp (hc q hq hq' hr)).1) x

end LinearTest.Cheeger
