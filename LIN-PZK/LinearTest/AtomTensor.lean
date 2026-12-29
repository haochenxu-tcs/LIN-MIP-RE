import LinearTest.AtomOverlap
import LinearTest.AtomMatrix
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# The tensor test for uniform matching (P G.2, E 9.2)

The unnormalized Frobenius model of the adjoint tensor representation
is conjugation by V ⊗ conjugate V. Its diagonal test has squared norm
equal to the dimension of V, even if some atoms have rank zero.
-/
noncomputable section
namespace LinearTest.Atom

open Matrix Finset
open scoped Matrix ComplexConjugate Kronecker BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {X : Type} [Fintype X] [DecidableEq X]
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}

private def kron (B : Matrix X X ℂ) := B ⊗ₖ B.map conj

omit [DecidableEq X] in
private theorem kron_mul (B C : Matrix X X ℂ) : kron (B * C) = kron B * kron C := by
  unfold kron
  rw [Matrix.map_mul, mul_kronecker_mul]

omit [Fintype X] in
private theorem kron_one : kron (1 : Matrix X X ℂ) = 1 := by
  rw [kron, Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one]

omit [Fintype X] [DecidableEq X] in
private theorem kron_star (B : Matrix X X ℂ) : kron Bᴴ = (kron B)ᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [kron, kronecker_apply, mul_comm]

/-- Unitary tensor-square action with conjugation on the second factor. -/
def tensor : U r →* ↥(unitaryGroup (Pt r × Pt r) ℂ) where
  toFun V := by
    have h1 : V.valᴴ * V.val = 1 := V.property.1
    have h2 : V.val * V.valᴴ = 1 := V.property.2
    refine ⟨kron V.val, ?_, ?_⟩
    · change (kron V.val)ᴴ * kron V.val = 1
      rw [← kron_star, ← kron_mul, h1, kron_one]
    · change kron V.val * (kron V.val)ᴴ = 1
      rw [← kron_star, ← kron_mul, h2, kron_one]
  map_one' := Subtype.ext kron_one
  map_mul' V W := Subtype.ext (kron_mul V.val W.val)

theorem tensor_apply (V : U r) (x y : Pt r × Pt r) :
    (tensor V).val x y = V.val x.1 y.1 * conj (V.val x.2 y.2) := rfl

def pairWeight (x : Pt r × Pt r) : ℝ :=
  if x.1.1 = x.2.1 then (Real.sqrt (r x.1.1 : ℝ))⁻¹ else 0

def omega (r : A → ℕ) : Matrix (Pt r × Pt r) (Pt r × Pt r) ℂ :=
  diagonal (fun x => (pairWeight x : ℂ))

private theorem pair_sum (f : Pt r × Pt r → ℝ) :
    (∑ x, pairWeight x * f x) =
      ∑ a, (∑ i : Fin (r a), ∑ j : Fin (r a), f (⟨a,i⟩,⟨a,j⟩)) / Real.sqrt (r a : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [Pt,Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single a]
  · rw [sum_div]
    apply sum_congr rfl
    intro j _
    simp [pairWeight, div_eq_mul_inv, mul_comm]
  · intro b _ hb
    simp [pairWeight,Ne.symm hb]
  · simp

private theorem weight_sq (r : A → ℕ) :
    (∑ x : Pt r × Pt r, pairWeight x ^ 2) = (Fintype.card (Pt r) : ℝ) := by
  simp only [sq]
  rw [pair_sum]
  simp only [Pt,Fintype.card_sigma,Nat.cast_sum,Fintype.card_fin]
  apply sum_congr rfl
  intro a _
  simp only [pairWeight,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases h : (r a : ℝ) = 0
  · simp [h]
  rw [← mul_assoc, ← div_eq_mul_inv,div_div,Real.mul_self_sqrt (by positivity), mul_div_cancel_right₀ _ h]

theorem omega_norm (r : A → ℕ) : ‖omega r‖^2 = (Fintype.card (Pt r) : ℝ) := by
  rw [omega, HS.sq_entries, ← weight_sq]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro j _ hj
    simp [diagonal_apply_ne _ hj.symm]
  · simp

private theorem unit_row (V : ↥(unitaryGroup X ℂ)) (i : X) :
    ∑ j, ‖V.val i j‖^2 = 1 := by
  have hunit : V.val * V.valᴴ = 1 := V.property.2
  have h := congrArg (fun M : Matrix X X ℂ => (M i i).re) hunit
  simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Matrix.one_apply_eq, Complex.one_re] using h

private theorem unit_col (V : ↥(unitaryGroup X ℂ)) (i : X) :
    ∑ j, ‖V.val j i‖^2 = 1 := by
  have h := unit_row V⁻¹ i
  change ∑ j, ‖V.valᴴ i j‖^2 = 1 at h
  simpa only [conjTranspose_apply, Complex.star_def, Complex.norm_conj] using h

private theorem diagonal_gap (V : ↥(unitaryGroup X ℂ)) (d : X → ℝ) :
    ‖V.val * diagonal (fun i => (d i : ℂ)) - diagonal (fun i => (d i : ℂ)) * V.val‖^2 =
      2 * ((∑ x, d x ^ 2) - ∑ x, d x * ∑ y, d y * ‖V.val x y‖^2) := by
  have hv (x y : X) :
      ‖(V.val * diagonal (fun i => (d i : ℂ)) - diagonal (fun i => (d i : ℂ)) * V.val) x y‖^2 =
        d x ^ 2 * ‖V.val x y‖^2 + d y ^ 2 * ‖V.val x y‖^2 -
          2 * (d x * (d y * ‖V.val x y‖^2)) := by
    rw [sub_apply, mul_diagonal,diagonal_mul,mul_comm (d x:ℂ),←mul_sub,
      ←Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  have hy : (∑ x,∑ y,d y^2 * ‖V.val x y‖^2) = ∑ y,d y^2 := by
    rw [sum_comm]
    simp only [← mul_sum, unit_col, mul_one]
  rw [HS.sq_entries]
  simp only [hv,sum_sub_distrib,sum_add_distrib]
  rw [hy]
  simp only [← mul_sum,unit_row,mul_one]
  ring

private theorem sum_rotate {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℝ) :
    (∑ i, ∑ j, ∑ a, f i j a) = ∑ a, ∑ i, ∑ j, f i j a := by
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]

private theorem rectangle {I J : Type} [Fintype I] [Fintype J] (d : I → J → ℝ) :
    (∑ i,∑ j,∑ k,∑ l, d i k * d j l) = (∑ i, ∑ k, d i k)^2 := by
  rw [sq,sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_mul_sum]

theorem cross_term (V : U r) :
    (∑ x, pairWeight x * ∑ y, pairWeight y * ‖(tensor V).val x y‖^2) = overlap r (weights V) := by
  simp_rw [pair_sum]
  unfold overlap
  apply sum_congr rfl
  intro b _
  rw [sum_rotate,sum_div]
  apply sum_congr rfl
  intro a _
  simp only [← sum_div,div_div,Real.sqrt_mul (Nat.cast_nonneg (r b))]
  rw [mul_comm (Real.sqrt (r a : ℝ))]
  simp only [tensor_apply,norm_mul,Complex.norm_conj,mul_pow,weights]
  rw [rectangle]

theorem tensor_gap (V : U r) :
    ‖(tensor V).val * omega r - omega r * (tensor V).val‖^2 =
      2 * ((Fintype.card (Pt r) : ℝ) - overlap r (weights V)) := by
  rw [omega, diagonal_gap (tensor V) pairWeight, weight_sq, cross_term]

end LinearTest.Atom
