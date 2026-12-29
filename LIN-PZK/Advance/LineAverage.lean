import Advance.LineRect

/-! # Exact intertwiner by finite group averaging

The exceptional points in the generator estimate can depend on the
element. The result is a single intertwiner for all coefficients. -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 500000
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Group A] [Fintype A]

def twistBlock (P : Free A X) (Q : Free A Y) (J : Matrix Y X ℂ) (a : A) :=
  pointColumns (Q.act a⁻¹) * J * pointColumns (P.act a)

def averagedBlock (P : Free A X) (Q : Free A Y) (J : Matrix Y X ℂ) :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a, twistBlock P Q J a

omit [Fintype A] in
theorem free_mul (P : Free A X) (a b : A) :
    pointColumns (P.act a) * pointColumns (P.act b) = pointColumns (P.act (a*b)) := by
  rw [pointColumns_mul]
  exact congrArg pointColumns (funext fun x => (P.mul a b x).symm)

omit [Fintype A] [Fintype X] in
theorem free_one [DecidableEq X] (P : Free A X) :
    pointColumns (P.act 1) = 1 := by
  ext i j
  simp [pointColumns,P.one,Matrix.one_apply]

theorem twist_move (P : Free A X) (Q : Free A Y) (J : Matrix Y X ℂ) (a b : A) :
    twistBlock P Q J a * pointColumns (P.act b) =
    pointColumns (Q.act b) * twistBlock P Q J (a*b) := by
  rw [twistBlock,twistBlock,Matrix.mul_assoc,free_mul,
    ← Matrix.mul_assoc (pointColumns (Q.act b)),
    ← Matrix.mul_assoc (pointColumns (Q.act b)),free_mul,_root_.mul_inv_rev,mul_inv_cancel_left]

theorem averaged_move (P : Free A X) (Q : Free A Y) (J : Matrix Y X ℂ) (b : A) :
    averagedBlock P Q J * pointColumns (P.act b) =
    pointColumns (Q.act b) * averagedBlock P Q J := by
  simp only [averagedBlock,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,twist_move]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulRight b)
    (fun a => pointColumns (Q.act b) * twistBlock P Q J a))

theorem averaged_all (P : Free A X) (Q : Free A Y) (J : Matrix Y X ℂ) (c : A → ℂ) :
    averagedBlock P Q J * shiftCombination P.act c =
    shiftCombination Q.act c * averagedBlock P Q J := by
  simp only [shiftCombination,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    averaged_move]

theorem twist_norm (P : Free A X) (Q : Free A Y) (J : Matrix Y X ℂ) (a : A) :
    ‖twistBlock P Q J a - J‖ = ‖J * pointColumns (P.act a) - pointColumns (Q.act a) * J‖ := by
  let u : unitaryGroup Y ℂ := ⟨pointColumns (Q.perm a),pointColumns_unitary _⟩
  rw [← HS.left u (twistBlock P Q J a - J)]
  change ‖pointColumns (Q.act a) * _‖ = _
  rw [Matrix.mul_sub,twistBlock,← Matrix.mul_assoc,← Matrix.mul_assoc,
    free_mul,mul_inv_cancel,free_one,Matrix.one_mul]

theorem averaged_norm (P : Free A X) (Q : Free A Y) (J : Matrix Y X ℂ) {ε : ℝ}
    (h : ∀ a, ‖J * pointColumns (P.act a) - pointColumns (Q.act a) * J‖ ≤ ε) :
    ‖averagedBlock P Q J - J‖ ≤ ε := by
  have he : averagedBlock P Q J - J =
      (Fintype.card A : ℂ)⁻¹ • ∑ a, (twistBlock P Q J a - J) := by
    rw [averagedBlock,sum_sub_distrib,smul_sub,sum_const,card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]
  rw [he,norm_smul,norm_inv,Complex.norm_natCast]
  have hp : (0:ℝ) < Fintype.card A := by positivity
  rw [inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ)
    (fun a _ => (twist_norm P Q J a).trans_le (h a))

end LinearTest.Path
