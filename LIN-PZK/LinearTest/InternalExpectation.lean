import LinearTest.InternalBicommutant

/-! # Operator-norm control for the trace projection onto a matrix algebra -/
noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Filter Center
open scoped Matrix Topology InnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n]
    (C : Subalgebra ℂ (Matrix n n ℂ)) (hc : starClosed C)

def dualUnits (hc : starClosed C) : Subgroup (unitaryGroup n ℂ) where
  carrier := {v | v.val ∈ dual C}
  one_mem' := (dual C).one_mem
  mul_mem' := fun ha hb => (dual C).mul_mem ha hb
  inv_mem' := fun ha => dual_closed C hc _ ha

def dualAction (hc : starClosed C) := Adjoint.rep.comp (dualUnits C hc).subtype

theorem fixed_dual (hc : starClosed C) : RelativeT.fixed (dualAction C hc) ⊤ = matrixSpace C := by
  ext x
  constructor
  · intro hx
    change mat x ∈ C
    rw [← bicommutant C hc]
    intro B hb
    suffices h : Commute (mat x) B from h.symm.eq
    refine commute_of_unitaries (dual C) (mat x) (dual_closed C hc) ?_ B hb
    intro v hv
    have he : Adjoint.rep v x = x := hx ⟨v,hv⟩ (Subgroup.mem_top _)
    have ht := norm_move v (mat x)
    rw [vec_mat,he,sub_self,norm_zero] at ht
    exact (sub_eq_zero.mp (norm_eq_zero.mp ht.symm)).symm
  · intro hx v _
    have hm : mat x * v.val.val = v.val.val * mat x := v.property (mat x) hx
    have ht := norm_move v.val (mat x)
    rw [vec_mat,hm,sub_self,norm_zero] at ht
    exact sub_eq_zero.mp (norm_eq_zero.mp ht)

theorem project_dual (hc : starClosed C) (A : Matrix n n ℂ) :
    project (dualAction C hc) (vec A) = vec (matrixExpectation C A) := by
  have hh : vec (matrixExpectation C A) =
      ((matrixSpace C).orthogonalProjection (vec A) : EuclideanSpace ℂ (n × n)) := vec_mat _
  rw [hh]
  exact Submodule.eq_orthogonalProjection_of_eq_submodule (fixed_dual C hc) _

private def rightMul (Y : Matrix n n ℂ) :
    EuclideanSpace ℂ (n × n) →ₗ[ℂ] EuclideanSpace ℂ (n × n) where
  toFun w := vec (mat w * Y)
  map_add' v w := by
    change vec ((mat v + mat w) * Y) = _
    rw [Matrix.add_mul]
    rfl
  map_smul' a v := by
    change vec ((a • mat v) * Y) = _
    rw [Matrix.smul_mul]
    rfl

theorem expectation_bound (hc : starClosed C) {A : Matrix n n ℂ} {R : ℝ} (ha : OpBound A R) :
    OpBound (matrixExpectation C A) R := by
  intro Y
  let D := Metric.closedBall (0 : EuclideanSpace ℂ (n × n)) (R * ‖Y‖)
  have hv : rightMul Y (vec (matrixExpectation C A)) ∈ D := by
    rw [← project_dual C hc]
    refine project_mem (dualAction C hc) (vec A) ((rightMul Y) ⁻¹' D)
      (Metric.isClosed_closedBall.preimage (rightMul Y).continuous_of_finiteDimensional)
      ((convex_closedBall _ _).linear_preimage (rightMul Y)) ?_
    intro v
    change vec (act v.val A * Y) ∈ D
    rw [Metric.mem_closedBall,dist_zero_right,norm_vec]
    exact opBound_act v.val ha Y
  change vec (matrixExpectation C A * Y) ∈ D at hv
  rwa [Metric.mem_closedBall,dist_zero_right,norm_vec] at hv

theorem expectation_nearest (hc : starClosed C) (A B : Matrix n n ℂ) (hb : B ∈ C) :
    ‖A - matrixExpectation C A‖ ≤ ‖A - B‖ := by
  have hf : vec B ∈ RelativeT.fixed (dualAction C hc) ⊤ := by
    rw [fixed_dual]
    exact hb
  have hm := project_nearest (dualAction C hc) (vec A) (vec B) hf
  rw [project_dual,norm_sub_rev (vec B)] at hm
  rw [← norm_vec,← norm_vec (A-B)]
  exact hm

theorem expectation_nonexpansive (A B : Matrix n n ℂ) :
    ‖matrixExpectation C A - matrixExpectation C B‖ ≤ ‖A-B‖ := by
  rw [← map_sub,← norm_vec,← norm_vec (A-B)]
  have he : vec (matrixExpectation C (A-B)) =
      ((matrixSpace C).orthogonalProjection (vec (A-B)) : EuclideanSpace ℂ (n × n)) := vec_mat _
  rw [he]
  exact ((matrixSpace C).orthogonalProjection.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (matrixSpace C).orthogonalProjection_norm_le)

end LinearTest.Internal
