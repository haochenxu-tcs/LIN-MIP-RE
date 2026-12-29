import LinearTest.AtomPhase
import LinearTest.AtomTransport
import Mathlib.Tactic.FieldSimp

/-!
# Rounding to cyclic phases (P §2.3)

A unitary approximated by a central diagonal, with small order-p residual,
is close to a central order-dividing-p diagonal in the same basis. This
estimate is independent of the number of atoms and all their ranks.
-/
noncomputable section
namespace LinearTest.Atom
open Matrix Finset
open scoped Matrix Real BigOperators ComplexConjugate
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {p : ℕ} [NeZero p]

private def ray (z : ℂ) := Complex.exp (z.arg * Complex.I)

private theorem ray_norm (z : ℂ) : ‖ray z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem ray_unit {z : ℂ} (hz : ‖z‖ = 1) : ray z = z := by
  simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

private theorem ray_dist (z : ℂ) : ‖ray z - z‖ = |1 - ‖z‖| := by
  have h : ray z - z = ((1 - ‖z‖ : ℝ) : ℂ) * ray z := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
    exact congrArg (ray z - ·) (Complex.norm_mul_exp_arg_mul_I z).symm
  rw [h, norm_mul, ray_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem chord (a : ℝ) :
    ‖Complex.exp (a * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos a := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, Complex.normSq_one, map_one, mul_one,
    Complex.exp_ofReal_mul_I_re]
  ring

private theorem chord_div (z : ℂ) (p : ℕ) [NeZero p] :
    ‖Complex.exp (((z.arg / p : ℝ) : ℂ) * Complex.I) - 1‖ ≤ ‖ray z - 1‖ := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.one_le
  have ha : |z.arg / (p : ℝ)| ≤ |z.arg| := by
    rw [abs_div,abs_of_nonneg (show 0 ≤ (p : ℝ) from Nat.cast_nonneg p)]
    exact div_le_self (abs_nonneg _) hp
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (Complex.abs_arg_le_pi z) ha
  rw [Real.cos_abs, Real.cos_abs] at hc
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ray, chord, chord]
  linarith

theorem root_near (p : ℕ) [NeZero p] {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ a : ZMod p, ‖z - ZMod.stdAddChar a‖ ≤ ‖z^p - 1‖ := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hpz : ray (z^p) = z^p := ray_unit (by rw [norm_pow,hz,one_pow])
  have he : Complex.exp ((p:ℂ) * (z.arg * Complex.I) - (z^p).arg * Complex.I) = 1 := by
    rw [Complex.exp_sub,Complex.exp_nat_mul,show Complex.exp (z.arg * Complex.I) = z from ray_unit hz,
      show Complex.exp ((z^p).arg * Complex.I) = z^p from hpz]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)))
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨n, ?_⟩
  have heq : z = ZMod.stdAddChar (n : ZMod p) *
      Complex.exp ((((z^p).arg / p : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_coe, ← Complex.exp_add,Complex.ofReal_div, Complex.ofReal_natCast]
    refine (ray_unit hz).symm.trans (congrArg Complex.exp ?_)
    field_simp
    linear_combination hn
  have h := chord_div (z^p) p
  rw [hpz] at h
  convert h using 1
  conv_lhs => arg 1; lhs; rw [heq]
  rw [← mul_sub_one, norm_mul, char_norm, one_mul]

variable {X : Type} [Fintype X] [DecidableEq X]

private def rowAt (M : Matrix X X ℂ) (i : X) : Matrix Unit X ℂ :=
  Matrix.of fun _ j => M i j

omit [DecidableEq X] in
private theorem row_sq (M : Matrix X X ℂ) (i : X) :
    ‖rowAt M i‖^2 = ∑ j, ‖M i j‖^2 := by
  rw [HS.sq_entries]
  simp [rowAt]

private theorem row_unit (V : ↥(unitaryGroup X ℂ)) (i : X) :
    ‖rowAt V.val i‖ = 1 := by
  have hunit : V.val * V.valᴴ = 1 := V.property.2
  have h := congrArg (fun M : Matrix X X ℂ => (M i i).re) hunit
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, row_sq, one_pow]
  simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Matrix.one_apply_eq, Complex.one_re] using h

private theorem row_diag (c : X → ℂ) (i : X) :
    ‖rowAt (diagonal c) i‖ = ‖c i‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), row_sq, sum_eq_single i]
  · rw [diagonal_apply_eq]
  · intro j _ hj
    simp [diagonal_apply_ne _ hj.symm]
  · simp

private theorem ray_cost (V : ↥(unitaryGroup X ℂ)) (c : X → ℂ) :
    ‖diagonal (ray ∘ c) - diagonal c‖ ≤ ‖V.val - diagonal c‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), diagonal_sub, diag_sq, HS.sq_entries]
  apply sum_le_sum
  intro i _
  rw [Function.comp_apply, ray_dist, ← row_diag c i, ← row_unit V i, ← row_sq]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _

private def rayDiag (c : X → ℂ) : ↥(unitaryGroup X ℂ) := by
  have h : (diagonal (ray ∘ c))ᴴ * diagonal (ray ∘ c) = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    convert diagonal_one (n := X) (α := ℂ) using 2
    funext i
    rw [Pi.star_apply,Function.comp_apply,mul_comm,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,ray_norm]
    simp
  exact ⟨diagonal (ray ∘ c), h, Matrix.mul_eq_one_comm.mp h⟩

private theorem pow_dist (V W : ↥(unitaryGroup X ℂ)) (n : ℕ) :
    ‖V.val ^ n - W.val ^ n‖ ≤ (n : ℝ) * ‖V.val - W.val‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (W.val ^ n * V.val) _).trans
    rw [← sub_mul,← mul_sub,HS.right]
    change ‖V.val ^ n - W.val ^ n‖ + ‖(W ^ n).val * (V.val - W.val)‖ ≤ _
    rw [HS.left]
    exact add_le_add ih le_rfl

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}

/-- Uniform dimension-free phase rounding, including vanishing atom ranks. -/
theorem phase_round (p : ℕ) [NeZero p] (V : U r) (c : A → ℂ) :
    ∃ f : A → ZMod p, ‖V.val - (phase (fun x : Pt r => f x.1)).val‖ ≤
      (2 + 2 * (p : ℝ)) * ‖V.val - diagA r c‖ + ‖V.val ^ p - 1‖ := by
  choose f hf using (fun a => root_near p (ray_norm (c a)))
  let W := rayDiag (fun x : Pt r => c x.1)
  have hW : W.val = diagonal (fun x : Pt r => ray (c x.1)) := rfl
  have hV : ‖V.val - W.val‖ ≤ 2 * ‖V.val - diagA r c‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (diagA r c) _).trans
    rw [norm_sub_rev (diagA r c), two_mul]
    exact add_le_add le_rfl (ray_cost V (fun x : Pt r => c x.1))
  have hR : ‖W.val - (phase (fun x : Pt r => f x.1)).val‖ ≤ ‖W.val ^ p - 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hW, phase_val, diagonal_pow,
      ← diagonal_one, diagonal_sub, diagonal_sub, diag_sq, diag_sq]
    apply sum_le_sum
    intro x _
    exact pow_le_pow_left₀ (norm_nonneg _) (hf x.1) _
  have hP := (pow_dist W V p).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_rev W.val V.val).le.trans hV) (Nat.cast_nonneg p))
  refine ⟨f,(norm_sub_le_norm_sub_add_norm_sub _ W.val _).trans ?_⟩
  linarith only [hV,hR,hP,norm_sub_le_norm_sub_add_norm_sub (W.val ^ p) (V.val ^ p) 1]

end LinearTest.Atom
