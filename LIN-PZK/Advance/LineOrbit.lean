import Advance.LineRect

/-! # All free copies have the same group algebra operator norm

Left regular coordinates are tested at every base point. No orbit
representatives, dimensions or Fourier estimates enter the bound. -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 500000
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Group A] [Fintype A]

def orbitMap (P : Free A X) (x : X) := pointColumns (fun a => P.act a x)

theorem orbit_comm (P : Free A X) (x : X) (b : A) :
    pointColumns (P.act b) * orbitMap P x =
    orbitMap P x * pointColumns (fun a => b*a) := by
  rw [orbitMap,pointColumns_mul,pointColumns_mul]
  exact congrArg pointColumns (funext fun a => (P.mul b a x).symm)

theorem orbit_adjoint (P : Free A X) (x : X) (b : A) :
    (orbitMap P x)ᴴ * pointColumns (P.act b) =
    pointColumns (fun a => b*a) * (orbitMap P x)ᴴ := by
  have h := congrArg conjTranspose (orbit_comm P x b⁻¹)
  have hp : (pointColumns (P.act b⁻¹))ᴴ = pointColumns (P.act b) := by
    change (pointColumns (P.perm b⁻¹))ᴴ = _
    rw [pointColumns_adjoint]
    change pointColumns (P.act (b⁻¹)⁻¹) = _
    rw [inv_inv]
  have hb : (pointColumns (fun a => b⁻¹*a))ᴴ = pointColumns (fun a => b*a) := by
    change (pointColumns (Equiv.mulLeft b⁻¹))ᴴ = _
    rw [pointColumns_adjoint]
    change pointColumns (fun a => (b⁻¹)⁻¹ * a) = _
    rw [inv_inv]
  rw [conjTranspose_mul,conjTranspose_mul,hp,hb] at h
  exact h

theorem orbit_all (P : Free A X) (x : X) (c : A → ℂ) :
    shiftCombination P.act c * orbitMap P x =
    orbitMap P x * shiftCombination (fun a b => a*b) c := by
  simp only [shiftCombination,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,orbit_comm]

theorem orbit_all_adjoint (P : Free A X) (x : X) (c : A → ℂ) :
    (orbitMap P x)ᴴ * shiftCombination P.act c =
    shiftCombination (fun a b => a*b) c * (orbitMap P x)ᴴ := by
  simp only [shiftCombination,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,orbit_adjoint]

theorem orbit_exact (P : Free A X) (x : X) (V : Matrix A Y ℂ) :
    ‖orbitMap P x * V‖ = ‖V‖ := by
  have hi : (orbitMap P x)ᴴ * orbitMap P x = 1 := pointColumns_isometry (P.inj x)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), HS.sq_trace,HS.sq_trace,
    conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (orbitMap P x)ᴴ,hi, Matrix.one_mul]

theorem orbit_sum (P : Free A X) (V : Matrix X Y ℂ) :
    ∑ x, ‖(orbitMap P x)ᴴ * V‖^2 = Fintype.card A * ‖V‖^2 := by
  simp only [orbitMap,HS.sq_entries,pointColumns_row]
  rw [sum_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_congr rfl fun a _ => ?_
  exact Equiv.sum_comp (P.perm a) (fun x => ∑ j, ‖V x j‖^2)

theorem opBound_free [Nonempty X] (P : Free A X) (Q : Free A Y)
    {c : A → ℂ} (h : OpBound (shiftCombination P.act c) 1) :
    OpBound (shiftCombination Q.act c) 1 := by
  intro V
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  apply (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ) < Fintype.card A)).mp
  rw [← orbit_sum Q,← orbit_sum Q]
  refine sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← Matrix.mul_assoc,orbit_all_adjoint,Matrix.mul_assoc,
    ← orbit_exact P x,← Matrix.mul_assoc,← orbit_all, Matrix.mul_assoc]
  exact (bound_columns h _).trans_eq (orbit_exact P x _)

end LinearTest.Path
