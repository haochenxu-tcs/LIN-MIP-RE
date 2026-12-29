import LinearTest.Signal
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-!
# Marker rank before rounding

Diagonalize the Gram matrix of the displacement D − I. Its complement
in 4I is the Gram matrix of D + I, so every nonzero eigenvalue contributes
at most four to the trace. The rank counts precisely these eigenvalues.
The resulting estimate applies directly to the unrounded unitary marker.
-/

noncomputable section
namespace LinearTest.PhaseRank
open Matrix HS Finset
open scoped Matrix MatrixGroups ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem gram_nonneg (A : Matrix n n ℂ) (i : n) :
    0 ≤ ((Aᴴ * A) i i).re := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_nonneg fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact sq_nonneg _

theorem trace_le_rank {A C : Matrix n n ℂ} (hA : A.IsHermitian)
    (hc : A + Cᴴ * C = 1 + 1 + 1 + 1) :
    A.trace.re ≤ 4 * (A.rank : ℝ) := by
  let W := hA.eigenvectorUnitary
  let L := hA.eigenvalues
  have hw : W.valᴴ * W.val = 1 := W.property.1
  have hw' : W.val * W.valᴴ = 1 := W.property.2
  have hl : W.valᴴ * A * W.val = diagonal (fun i => (L i : ℂ)) :=
    hA.star_mul_self_mul_eq_diagonal
  have hd : diagonal (fun i => (L i : ℂ)) + (C * W.val)ᴴ * (C * W.val) =
      1 + 1 + 1 + 1 := by
    rw [← hl, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Cᴴ,
      ← Matrix.add_mul, ← Matrix.mul_add, hc]
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hw]
  have hb (i : n) : L i ≤ 4 := by
    have he := congrArg (fun X : Matrix n n ℂ => (X i i).re) hd
    simp only [add_apply, diagonal_apply_eq, Complex.add_re, Complex.ofReal_re,
      one_apply_eq, Complex.one_re] at he
    linarith only [he, gram_nonneg (C * W.val) i]
  have ht : A.trace.re = ∑ i, L i := by
    have he : (diagonal (fun i => (L i : ℂ))).trace = A.trace := by
      rw [← hl, trace_mul_comm, ← Matrix.mul_assoc, hw', Matrix.one_mul]
    rw [← he, trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
  rw [ht, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  calc
    _ ≤ ∑ i, if L i ≠ 0 then (4 : ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : L i = 0
      · simp [hi]
      · rw [if_pos hi]
        exact hb i
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The normalized Hilbert–Schmidt displacement is controlled by the
codimension of the fixed subspace in the original basis. -/
theorem dist_sq_le_rank (D : unitaryGroup n ℂ) :
    dist₂ D 1 ^ 2 ≤ 4 * ((D.val - 1).rank : ℝ) / Fintype.card n := by
  have hD : D.valᴴ * D.val = 1 := D.property.1
  have he : (D.val - 1)ᴴ * (D.val - 1) + (D.val + 1)ᴴ * (D.val + 1) = 1 + 1 + 1 + 1 := by
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_one,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hD]
    abel
  have ht := trace_le_rank (isHermitian_transpose_mul_self _) he
  rw [rank_conjTranspose_mul_self] at ht
  rw [normalized]
  exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

variable [Nonempty n]

/-- Lower bound for the marker rank from the multiplication table and
negative pin alone. No prior diagonalization, rounding or exact group
representation is required. -/
theorem pinned (R : Type*) [CommRing R] (ρ : SL(2,R) → unitaryGroup n ℂ) {ε : ℝ}
    (hm : ∀ a b, dist₂ (ρ a * ρ b) (ρ (a * b)) ≤ ε) :
    (max 0 (2 - (9 * ε + dist₂ Signal.negId (ρ (Signal.center R)))))^2 / 144 ≤
      (((ρ (Signal.upper R)).val - 1).rank : ℝ) / Fintype.card n := by
  have h : max 0 (2 - (9 * ε + dist₂ Signal.negId (ρ (Signal.center R)))) ≤
      6 * dist₂ (ρ (Signal.upper R)) 1 := by
    refine max_le (mul_nonneg (by norm_num) (invariant.nonneg _ _)) ?_
    linarith only [Signal.pinned R ρ hm]
  have hs := dist_sq_le_rank (ρ (Signal.upper R))
  rw [mul_div_assoc] at hs
  linarith only [pow_le_pow_left₀ (le_max_left _ _) h 2, hs]

end LinearTest.PhaseRank
