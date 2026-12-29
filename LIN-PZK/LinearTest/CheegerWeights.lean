import LinearTest.CheegerChannel
import Mathlib.Data.Matrix.Rank

/-!
# From projection cuts to a symmetric stochastic matrix (P L.1)

In an arbitrary orthonormal basis the rank-one coordinate projections
give a scalar matrix of transition weights. Its cuts are evaluated by the
corresponding sums of projections, with rank equal to the set cardinality.
-/

noncomputable section
namespace LinearTest.Cheeger
open Matrix Finset
open scoped Matrix ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ)

def spectral (t : n → ℂ) : Matrix n n ℂ := U.val * diagonal t * U.valᴴ

theorem spectral_trace (t : n → ℂ) : (spectral U t).trace = ∑ i, t i := by
  rw [spectral, trace_mul_comm, ← Matrix.mul_assoc, show U.valᴴ * U.val = 1 from U.property.1,
    Matrix.one_mul, trace_diagonal]

theorem spectral_mul (t s : n → ℂ) :
    spectral U t * spectral U s = spectral U (fun i => t i * s i) := by
  unfold spectral
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, ← Matrix.mul_assoc U.valᴴ,
    show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc U.val, diagonal_mul_diagonal]

def cutProj (S : Finset n) := spectral U (fun i => if i ∈ S then 1 else 0)

theorem cut_herm (S : Finset n) : (cutProj U S).IsHermitian := by
  have hp : (cutProj U S).PosSemidef := by
    unfold cutProj spectral
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  exact hp.isHermitian

theorem cut_sq (S : Finset n) : cutProj U S * cutProj U S = cutProj U S := by
  rw [cutProj, spectral_mul]
  apply congrArg (spectral U)
  funext i
  split <;> simp

theorem cut_rank (S : Finset n) : (cutProj U S).rank = S.card := by
  classical
  unfold cutProj spectral
  rw [rank_mul_eq_left_of_isUnit_det U.valᴴ _ (UnitaryGroup.det_isUnit U⁻¹),
    rank_mul_eq_right_of_isUnit_det _ _ (UnitaryGroup.det_isUnit U), rank_diagonal,
    Fintype.card_subtype]
  congr 1
  ext i
  by_cases h : i ∈ S <;> simp [h]

def atom (i : n) := cutProj U {i}

theorem atom_herm (i : n) : (atom U i)ᴴ = atom U i := cut_herm U _

theorem atom_trace (i : n) : (atom U i).trace = 1 := by
  simp [atom, cutProj, spectral_trace]

theorem atom_positive (i : n) : (atom U i).PosSemidef := by
  have he : (atom U i)ᴴ * atom U i = atom U i := by
    rw [atom_herm]
    exact cut_sq U _
  rw [← he]
  exact posSemidef_conjTranspose_mul_self _

theorem atom_sum (S : Finset n) : ∑ i ∈ S, atom U i = cutProj U S := by
  unfold atom cutProj spectral
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply,diagonal_apply_ne _ h]

theorem atom_all : ∑ i, atom U i = 1 := by
  rw [atom_sum, cutProj, spectral]
  simp only [mem_univ, if_true, diagonal_one, Matrix.mul_one]
  exact U.property.2

theorem spectral_sum (t : n → ℂ) : spectral U t = ∑ i, t i • atom U i := by
  unfold atom cutProj spectral
  simp only [← Matrix.smul_mul _ (U.val * _) U.valᴴ, ← Matrix.mul_smul]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply, mul_ite]
  · simp [Matrix.sum_apply,diagonal_apply_ne _ h]

variable {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

def weight (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (i j : n) : ℝ :=
  (atom U i * H (atom U j)).trace.re

private theorem trace_nonneg {x : Matrix n n ℂ} (hx : x.PosSemidef) : 0 ≤ x.trace.re := by
  rw [trace, Complex.re_sum]
  apply sum_nonneg
  intro i _
  have he : star (Pi.single i (1 : ℂ) : n → ℂ) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  have hi : 0 ≤ x i i := by simpa [he] using hx.2 (Pi.single i 1)
  exact (Complex.nonneg_iff.mp hi).1

theorem weight_nonneg (h : Channel H) (i j : n) : 0 ≤ weight U H i j := by
  have hp := h.positive _ (atom_positive U j)
  have ht := trace_nonneg (hp.mul_mul_conjTranspose_same (atom U i))
  rw [atom_herm, trace_mul_comm, ← Matrix.mul_assoc,
    show atom U i * atom U i = atom U i from cut_sq U _] at ht
  exact ht

theorem weight_symm (h : Channel H) (i j : n) : weight U H i j = weight U H j i := by
  have ht := h.adjoint (atom U i) (atom U j)
  rw [atom_herm, ← h.map_star, atom_herm, trace_mul_comm (H _)] at ht
  exact congrArg Complex.re ht

theorem weight_row (h : Channel H) (i : n) : ∑ j, weight U H i j = 1 := by
  unfold weight
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, ← map_sum, atom_all, h.unital,
    Matrix.mul_one, atom_trace, Complex.one_re]

theorem weight_cut (h : Channel H) {b : ℝ}
    (hc : ∀ q : Matrix n n ℂ, q.IsHermitian → q * q = q → 2 * q.rank ≤ Fintype.card n →
      b * q.rank ≤ ((1 - q) * H q).trace.re)
    (S : Finset n) (hs : 2 * S.card ≤ Fintype.card n) :
    b * S.card ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, weight U H i j := by
  have ha := hc (cutProj U S) (cut_herm U S) (cut_sq U S) (by rwa [cut_rank])
  rw [cut_rank] at ha
  have he : 1 - cutProj U S = ∑ j ∈ Sᶜ, atom U j := by
    apply sub_eq_iff_eq_add.mpr
    rw [← atom_sum, sum_compl_add_sum, atom_all]
  rw [he, ← atom_sum, map_sum, Matrix.mul_sum, trace_sum, Complex.re_sum] at ha
  refine ha.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
  exact sum_congr rfl (fun j _ => weight_symm U h j i)

end LinearTest.Cheeger
