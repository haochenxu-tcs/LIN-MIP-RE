import LinearTest.CheegerChannel

/-!
# Complex matrices in the symmetric Cheeger estimate (P L.1, E F.1)

The two Hermitian parts contribute additively to both sides. Traces of
mixed products of Hermitian matrices are real, so the two cross terms
vanish after taking the real part.
-/
noncomputable section
namespace LinearTest.Cheeger
open Matrix
open scoped Matrix ComplexConjugate
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n : Type} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

theorem variance_norm (x : Matrix n n ℂ) :
    variance x = ‖x - (x.trace / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)‖^2 := by
  by_cases hn : (Fintype.card n : ℂ) = 0
  · have hh : (Fintype.card n : ℝ) = 0 := by exact_mod_cast hn
    simp [variance,hn,hh]
  let c := x.trace / (Fintype.card n : ℂ)
  have ht : x.trace - c * Fintype.card n = 0 := by
    rw [show c = _ from rfl,div_mul_cancel₀ _ hn,sub_self]
  have hm : (c * star x.trace).re = ‖x.trace‖^2 / Fintype.card n := by
    rw [show c = _ from rfl,div_mul_eq_mul_div,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  change variance x = ‖x - c • (1 : Matrix n n ℂ)‖^2
  rw [variance,HS.sq_trace,HS.sq_trace,conjTranspose_sub,conjTranspose_smul,
    conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_sub,trace_smul,trace_conjTranspose,
    trace_smul,trace_sub,trace_smul,trace_one,smul_eq_mul,smul_eq_mul,smul_eq_mul,ht,
    mul_zero,sub_zero,Complex.sub_re,hm]

omit [DecidableEq n] in
private theorem trace_real {A : Matrix n n ℂ} (h : A.IsHermitian) : A.trace.im = 0 := by
  have hh : star A.trace = A.trace := (trace_conjTranspose A).symm.trans (congrArg trace h.eq)
  have ht := congrArg Complex.im hh
  rw [Complex.star_def,Complex.conj_im] at ht
  linarith

omit [DecidableEq n] in
private theorem cross_real {A B : Matrix n n ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hh : star (A*B).trace = (A*B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, ha.eq,hb.eq,trace_mul_comm]
  have ht := congrArg Complex.im hh
  rw [Complex.star_def,Complex.conj_im] at ht
  linarith

omit [DecidableEq n] in
private theorem cross_split {A B C D : Matrix n n ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) :
    ((A + Complex.I • B)ᴴ * (C + Complex.I • D)).trace.re =
      (Aᴴ * C).trace.re + (Bᴴ * D).trace.re := by
  simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_I,
    ha.eq,hb.eq,Matrix.add_mul,Matrix.mul_add, Matrix.smul_mul,Matrix.mul_smul,
    trace_add,trace_smul,smul_eq_mul,mul_add,neg_mul,← mul_assoc,Complex.I_mul_I,neg_one_mul,
    neg_neg,Complex.add_re,Complex.neg_re,Complex.I_mul_re,Complex.neg_im,Complex.I_mul_im,
    cross_real ha hd,cross_real hb hc]
  ring

omit [DecidableEq n] in
private theorem variance_split {A B : Matrix n n ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    variance (A + Complex.I • B) = variance A + variance B := by
  rw [variance,variance,variance,HS.sq_trace,HS.sq_trace,HS.sq_trace,cross_split ha hb ha hb,
    trace_add, trace_smul,smul_eq_mul]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.I_mul_re,Complex.I_mul_im,trace_real ha,trace_real hb]
  ring

omit [Fintype n] [DecidableEq n] in
private theorem split_hermitian (x : Matrix n n ℂ) :
    ∃ A B : Matrix n n ℂ, A.IsHermitian ∧ B.IsHermitian ∧ x = A + Complex.I • B := by
  refine ⟨(2:ℂ)⁻¹ • (x + xᴴ), (-Complex.I / 2) • (x - xᴴ),?_,?_,?_⟩
  · rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,
      add_comm xᴴ]
    simp [Complex.star_def]
  · rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      ← neg_sub x,smul_neg,← neg_smul]
    simp [Complex.star_def,neg_div]
  · rw [smul_smul,show Complex.I * (-Complex.I / 2) = (2:ℂ)⁻¹ by
      rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_div],
      ← smul_add,add_add_sub_cancel,← two_smul ℂ x,inv_smul_smul₀ (by norm_num)]

private theorem energy_split (h : Channel H) {A B : Matrix n n ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    energy H (A + Complex.I • B) = energy H A + energy H B := by
  have he {C : Matrix n n ℂ} (hc : C.IsHermitian) : (C - H C).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_sub,← h.map_star,hc.eq]
  rw [energy,energy,energy,map_add,map_smul,
    show A + Complex.I • B - (H A + Complex.I • H B) =
      A - H A + Complex.I • (B - H B) by rw [smul_sub]; abel]
  exact cross_split ha hb (he ha) (he hb)

/-- Trace self-adjointness ensures that passing to the real part loses nothing. -/
theorem energy_trace (h : Channel H) (x : Matrix n n ℂ) :
    (energy H x : ℂ) = (xᴴ * (x - H x)).trace := by
  have he : star (xᴴ * (x - H x)).trace = (xᴴ * (x - H x)).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_sub,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.mul_sub,trace_sub,trace_sub,h.adjoint]
  have hi := congrArg Complex.im he
  rw [Complex.star_def, Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem complex_of_hermitian (h : Channel H) {b : ℝ}
    (hh : ∀ x, x.IsHermitian → energy H x ≥ b^2/2 * variance x) (x : Matrix n n ℂ) :
    energy H x ≥ b^2/2 * variance x := by
  obtain ⟨A,B,ha,hb,rfl⟩ := split_hermitian x
  rw [energy_split h ha hb,variance_split ha hb,mul_add]
  exact add_le_add (hh _ ha) (hh _ hb)

end LinearTest.Cheeger
