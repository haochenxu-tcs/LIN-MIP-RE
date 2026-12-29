import LinearTest.HilbertSchmidt
import LinearTest.UniformT
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conjugation on Hilbert–Schmidt matrices (P G.2)

An explicit vectorization identifies unnormalized Frobenius norm with
the Euclidean norm. The scaled displacement formula accepts an arbitrary
real scalar, allowing the dimension to vary.
-/

noncomputable section
namespace LinearTest.Adjoint
open Matrix Filter
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

section Coordinates
variable {n : Type}

def vec (M : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  (EuclideanSpace.equiv _ _).symm (fun i => M i.1 i.2)

def mat (v : EuclideanSpace ℂ (n × n)) : Matrix n n ℂ :=
  Matrix.of fun i j => v (i,j)

theorem vec_mat (v : EuclideanSpace ℂ (n × n)) : vec (mat v) = v := by
  apply PiLp.ext
  intro i
  rfl

theorem mat_vec (M : Matrix n n ℂ) : mat (vec M) = M := rfl

variable [Fintype n]

theorem norm_vec (M : Matrix n n ℂ) : ‖vec M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), HS.sq_entries,
    PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

theorem norm_mat (v : EuclideanSpace ℂ (n × n)) : ‖mat v‖ = ‖v‖ := by
  rw [← norm_vec, vec_mat]

variable [DecidableEq n]

def act (V : unitaryGroup n ℂ) (M : Matrix n n ℂ) : Matrix n n ℂ :=
  V.val * M * (V⁻¹).val

theorem act_mul (V W : unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    act (V * W) M = act V (act W M) := by
  unfold act
  rw [_root_.mul_inv_rev]
  change V.val * W.val * M * ((W⁻¹).val * (V⁻¹).val) = _
  simp only [Matrix.mul_assoc]

theorem act_one (M : Matrix n n ℂ) : act 1 M = M := by
  unfold act
  rw [inv_one]
  change (1 : Matrix n n ℂ) * M * 1 = _
  simp

def isometry (V : unitaryGroup n ℂ) :
    EuclideanSpace ℂ (n × n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n × n) where
  toFun v := vec (act V (mat v))
  invFun v := vec (act V⁻¹ (mat v))
  left_inv v := by simp only [mat_vec, ← act_mul, inv_mul_cancel, act_one, vec_mat]
  right_inv v := by simp only [mat_vec, ← act_mul, mul_inv_cancel, act_one, vec_mat]
  map_add' v w := by
    change vec (V.val * (mat v + mat w) * (V⁻¹).val) = _
    rw [mul_add, add_mul]
    rfl
  map_smul' a v := by
    change vec (V.val * (a • mat v) * (V⁻¹).val) = _
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  norm_map' v := by
    change ‖vec (act V (mat v))‖ = _
    rw [norm_vec, act, HS.right, HS.left, norm_mat]

def rep : unitaryGroup n ℂ →*
    (EuclideanSpace ℂ (n × n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n × n)) where
  toFun := isometry
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    change vec (act 1 (mat v)) = v
    rw [act_one, vec_mat]
  map_mul' V W := by
    apply LinearIsometryEquiv.ext
    intro v
    change vec (act (V * W) (mat v)) = vec (act V (mat (vec (act W (mat v)))))
    rw [mat_vec, act_mul]

theorem rep_vec (V : unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    rep V (vec M) = vec (act V M) := rfl

theorem norm_move (V : unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    ‖rep V (vec M) - vec M‖ = ‖V.val * M - M * V.val‖ := by
  rw [rep_vec]
  change ‖vec (act V M - M)‖ = _
  have hv : (V⁻¹).val * V.val = 1 := congrArg Subtype.val (inv_mul_cancel V)
  rw [norm_vec, ← HS.right V (act V M - M), sub_mul, act, Matrix.mul_assoc _ (V⁻¹).val,
    hv, Matrix.mul_one]

theorem norm_scaled (V : unitaryGroup n ℂ) (M : Matrix n n ℂ) (k : ℝ) :
    ‖rep V ((k : ℂ) • vec M) - (k : ℂ) • vec M‖ = ‖k * ‖V.val * M - M * V.val‖‖ := by
  rw [map_smul, ← smul_sub, norm_smul, Complex.norm_real, norm_move, norm_mul, norm_norm]

end Coordinates


/-- Displacement under conjugation is uniform over the group along any
sequence of finite unitary representations, with arbitrary real rescaling. -/
theorem adjoint_uniform {Γ : Type} [Group Γ] (h : RelativeT.Property Γ ⊤)
    {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (ρ : ∀ i, Γ →* Matrix.unitaryGroup (n i) ℂ)
    (M : ∀ i, Matrix (n i) (n i) ℂ) (k : ℕ → ℝ)
    (hx : ∀ g, Tendsto (fun i => k i * ‖(ρ i g).val * M i - M i * (ρ i g).val‖)
      atTop (𝓝 0)) (g : ℕ → Γ) :
    Tendsto (fun i => k i * ‖(ρ i (g i)).val * M i - M i * (ρ i (g i)).val‖)
      atTop (𝓝 0) := by
  have hx' (u : Γ) : Tendsto (fun i =>
      ‖rep (ρ i u) ((k i : ℂ) • vec (M i)) - (k i : ℂ) • vec (M i)‖)
      atTop (𝓝 0) := by
    simp_rw [norm_scaled]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (hx u)
  have ht := UniformT.uniform h (E := fun i => EuclideanSpace ℂ (n i × n i))
    (fun i => rep.comp (ρ i)) (fun i => (k i : ℂ) • vec (M i)) hx' g
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [MonoidHom.comp_apply, norm_scaled] using ht

end LinearTest.Adjoint
