import LinearTest.InternalMixing

/-! # The lazy matrix channel and its powers -/
noncomputable section
namespace LinearTest.Internal
open Matrix Filter Center Adjoint Finset
open scoped Matrix Topology ComplexOrder BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {J n : Type} [Fintype J] [Fintype n] [DecidableEq n]

def lazyMatrix (v : J → unitaryGroup n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ((1/2:ℝ) : ℂ) • (LinearMap.id + Cheeger.doubled v)

theorem lazyMatrix_apply (v : J → unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    lazyMatrix v A = halfSum A (Cheeger.doubled v A) := by
  simp only [lazyMatrix,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
    Complex.coe_smul,halfSum]

omit [DecidableEq n] in
private theorem half_positive {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (halfSum A B).PosSemidef := by
  have h := ha.add hb
  constructor
  · rw [halfSum,Matrix.IsHermitian,conjTranspose_smul,star_trivial,h.isHermitian.eq]
  · intro w
    rw [halfSum,smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (h.2 w)

theorem lazy_energy_matrix [Nonempty J] (v : J → unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    Cheeger.energy (lazyMatrix v) A = (𝔼 j, ‖(v j).val * A - A * (v j).val‖^2) / 4 := by
  have he := Cheeger.doubled_energy v A
  rw [Cheeger.energy,Matrix.mul_sub,trace_sub,Complex.sub_re] at he
  rw [Cheeger.energy,lazyMatrix_apply,halfSum,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_add,trace_sub,trace_smul,trace_add,Complex.sub_re,Complex.smul_re,
    Complex.add_re,smul_eq_mul]
  linarith only [he]

theorem lazy_channel [Nonempty J] (v : J → unitaryGroup n ℂ) :
    Cheeger.Channel (lazyMatrix v) := by
  have h := Cheeger.doubled_channel v
  constructor
  · intro A ha
    rw [lazyMatrix_apply]
    exact half_positive ha (h.positive _ ha)
  · rw [lazyMatrix_apply,h.unital,halfSum_self]
  · intro A
    rw [lazyMatrix_apply,halfSum,trace_smul,trace_add,h.trace]
    exact halfSum_self _
  · intro A B
    rw [lazyMatrix_apply,lazyMatrix_apply,halfSum,halfSum,Matrix.mul_smul,Matrix.mul_add,
      conjTranspose_smul,star_trivial,conjTranspose_add,Matrix.smul_mul,Matrix.add_mul,
      trace_smul,trace_smul,trace_add,trace_add,h.adjoint]

theorem power_channel [Nonempty J] (v : J → unitaryGroup n ℂ) (a : ℕ) :
    Cheeger.Channel (lazyMatrix v ^ a) := by
  have h := lazy_channel v
  induction a with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ ha => ha,rfl,fun _ => rfl,fun _ _ => rfl⟩
  | succ a ih =>
    constructor
    · intro A ha
      rw [pow_succ',Module.End.mul_apply]
      exact h.positive _ (ih.positive _ ha)
    · rw [pow_succ',Module.End.mul_apply,ih.unital,h.unital]
    · intro A
      rw [pow_succ',Module.End.mul_apply,h.trace,ih.trace]
    · intro A B
      conv_lhs => rw [pow_succ',Module.End.mul_apply,h.adjoint,ih.adjoint]
      rw [pow_succ,Module.End.mul_apply]

def matrixPair (v : unitaryGroup n ℂ) (A : Matrix n n ℂ) :=
  halfSum (halfSum A (act v A)) (halfSum A (act v⁻¹ A))

private theorem matrixPair_alt (v : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    matrixPair v A = halfSum A (halfSum (v.val * A * v.valᴴ) (v.valᴴ * A * v.val)) := by
  rw [matrixPair,act,act,inv_inv]
  change halfSum (halfSum A (v.val * A * v.valᴴ))
    (halfSum A (v.valᴴ * A * v.val)) = _
  unfold halfSum
  rw [← smul_add,add_add_add_comm,smul_add,← two_smul ℝ,smul_smul]
  norm_num

theorem lazyMatrix_mean [Nonempty J] (v : J → unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    lazyMatrix v A = mean (fun j => matrixPair (v j) A) := by
  have he (f : J → Matrix n n ℂ) : mean f = 𝔼 j, f j := by
    rw [mean,expect,← NNRat.cast_smul_eq_nnqsmul ℝ]
    simp
  rw [lazyMatrix_apply,Cheeger.doubled_apply,he]
  simp only [matrixPair_alt,halfSum,← smul_expect,expect_add_distrib,Fintype.expect_const]

omit [DecidableEq n] in
theorem half_bound {A B : Matrix n n ℂ} {R : ℝ} (ha : OpBound A R)
    (hb : OpBound B R) : OpBound (halfSum A B) R := by
  intro Y
  rw [halfSum,Matrix.smul_mul,Matrix.add_mul,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := (norm_add_le ..).trans (add_le_add (ha Y) (hb Y))
  linarith only [h]

omit [DecidableEq n] in
theorem mean_bound [Nonempty J] {A : J → Matrix n n ℂ} {R : ℝ} (ha : ∀ j, OpBound (A j) R) :
    OpBound (mean A) R := by
  intro Y
  rw [mean,Matrix.smul_mul,Matrix.sum_mul,norm_smul,Real.norm_of_nonneg (by positivity)]
  have he := (norm_sum_le univ (fun j => A j * Y)).trans (sum_le_sum fun j _ => ha j Y)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (Fintype.card J:ℝ)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

theorem lazy_bound [Nonempty J] (v : J → unitaryGroup n ℂ) {A : Matrix n n ℂ}
    {R : ℝ} (ha : OpBound A R) : OpBound (lazyMatrix v A) R := by
  rw [lazyMatrix_mean]
  exact mean_bound (fun j => half_bound (half_bound ha (opBound_act (v j) ha))
    (half_bound ha (opBound_act (v j)⁻¹ ha)))

theorem power_bound [Nonempty J] (v : J → unitaryGroup n ℂ) (a : ℕ)
    {A : Matrix n n ℂ} {R : ℝ} (ha : OpBound A R) :
    OpBound ((lazyMatrix v ^ a) A) R := by
  induction a with
  | zero => rw [pow_zero]; exact ha
  | succ a ih => rw [pow_succ',Module.End.mul_apply]; exact lazy_bound _ ih

end LinearTest.Internal
