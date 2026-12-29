import LinearTest.AtomCore

/-!
# Atom couplings of unitary matrices (P §2.3, E 6.3)

The matrix indexed by the numbered points uses the basis in which center
elements are diagonal and constant within each atom. The coupling counts
units of rank, with the target atom as its first argument.
-/
noncomputable section
namespace LinearTest.Atom

open Matrix Finset
open scoped Matrix ComplexConjugate BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}

theorem weights_inv (V : U r) : weights V⁻¹ = flip (weights V) := by
  funext b a
  change (∑ i : Fin (r b), ∑ j : Fin (r a), ‖V.valᴴ ⟨b,i⟩ ⟨a,j⟩‖^2) = _
  rw [sum_comm]
  simp only [flip, weights, conjTranspose_apply, Complex.star_def, Complex.norm_conj]

theorem row_weight (V : U r) (b : A) : ∑ a, weights V b a = (r b : ℝ) := by
  have hunit : V.val * V.valᴴ = 1 := V.property.2
  have hi (i : Pt r) : ∑ j, ‖V.val i j‖^2 = 1 := by
    have h := congrArg (fun M : Matrix (Pt r) (Pt r) ℂ => (M i i).re) hunit
    simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
      Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Matrix.one_apply_eq, Complex.one_re] using h
  simp only [Pt, Fintype.sum_sigma] at hi
  unfold weights
  rw [sum_comm]
  simp only [hi, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]

theorem coupling (V : U r) : Coupling r (weights V) := by
  refine ⟨fun b a => ?_, row_weight V, fun a => ?_⟩
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  · simpa only [weights_inv, flip] using row_weight V⁻¹ a

theorem cost_eq (V : U r) (f g : A → ℂ) :
    Cost (weights V) f g = ‖V.val * diagA r f - diagA r g * V.val‖^2 := by
  have hij (i j : Pt r) :
      (V.val * diagA r f - diagA r g * V.val) i j = V.val i j * (f j.1 - g i.1) := by
    rw [sub_apply, diagA, diagA, mul_diagonal, diagonal_mul, mul_comm (g i.1), mul_sub]
  rw [HS.sq_entries]
  simp only [hij, norm_mul, mul_pow, Pt, Fintype.sum_sigma, Cost, weights, sum_mul]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

end LinearTest.Atom
