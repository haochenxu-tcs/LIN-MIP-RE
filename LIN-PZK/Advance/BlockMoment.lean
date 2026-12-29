import Advance.BlockGap

/-! # ALT Theorem 5.2, the fourth moment inequality (5.4)

The orientation places the larger block Q on the right and the smaller P
on the left. The bound itself does not require this dimension inequality.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}

variable {Q A W : Matrix n n ℂ} {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
  {σ μ ρ : ℝ}
attribute [local instance] Matrix.frobeniusNormedSpace

theorem pairing_bound (X Y : Matrix n n ℂ) : pairing X Y ≤ ‖X‖*‖Y‖ := by
  by_cases hx : X=0
  · simp [hx,pairing]
  by_cases hy : Y=0
  · simp [hy,pairing]
  have hn := sq_nonneg ‖‖X‖ • Y - ‖Y‖ • X‖
  rw [norm_sub_sq_pair,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _),conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,Complex.smul_re,Complex.smul_re,
    smul_eq_mul,smul_eq_mul] at hn
  apply (mul_le_mul_iff_of_pos_left
    (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))).mp
  unfold pairing
  linarith only [hn]

theorem pairing_sq (X Y : Matrix n n ℂ) :
    pairing X Y ^ 2 ≤ ‖X‖^2*‖Y‖^2 := by
  have h : |pairing X Y| ≤ ‖X‖*‖Y‖ := by
    refine abs_le.mpr ⟨?_,pairing_bound X Y⟩
    have hh := pairing_bound X (-Y)
    rw [pairing,Matrix.mul_neg,trace_neg,Complex.neg_re,norm_neg] at hh
    exact neg_le.mp hh
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

omit [DecidableEq n] in
theorem herm_trace_im {X : Matrix n n ℂ} (h : Xᴴ=X) : X.trace.im=0 := by
  have hi := congrArg Complex.im (trace_conjTranspose X)
  rw [h,Complex.star_def,Complex.conj_im] at hi
  linarith

theorem gram_moment (V : Matrix n n ℂ) : ‖Vᴴ*V‖^2 = ‖V*Vᴴ‖^2 := by
  rw [HS.sq_trace,HS.sq_trace,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc Vᴴ,
    trace_mul_comm Vᴴ]
  simp only [Matrix.mul_assoc]

theorem moment_cauchy (hp : Projection P) (hv : P*V=V) :
    (‖V‖^2)^2 ≤ P.trace.re * ‖Vᴴ*V‖^2 := by
  have h := pairing_sq P (V*Vᴴ)
  rw [pairing,hp.herm,← Matrix.mul_assoc,hv,trace_mul_comm,← HS.sq_trace,
    hp.normSq,← gram_moment] at h
  exact h

theorem moment_bound (hq : Projection Q) (hv : V*Q=V)
    (hn : ‖V‖^2=Q.trace.re) (hne : 0 < Q.trace.re)
    (hs : (F (Vᴴ*V) - (F V)ᴴ*F V).PosSemidef) (he : F V=μ • V)
    (hd : ∀ X, Q*X=X → X*Q=X →
      ‖F X - (X.trace / Q.trace) • Q‖ ≤ σ * ‖X‖) :
    (μ^2-σ)*‖Vᴴ*V‖^2 ≤ Q.trace.re := by
  let A := Vᴴ*V
  have ha : Aᴴ=A := (posSemidef_conjTranspose_mul_self V).isHermitian.eq
  have hr : A*Q=A := by rw [show A=Vᴴ*V from rfl,Matrix.mul_assoc,hv]
  have hl : Q*A=A := by
    simpa only [conjTranspose_mul,ha,hq.herm] using congrArg conjTranspose hr
  have ht : A.trace=Q.trace := by
    apply Complex.ext
    · exact (HS.sq_trace V).symm.trans hn
    · rw [herm_trace_im ha,herm_trace_im hq.herm]
  have hz : Q.trace ≠ 0 := fun h => by rw [h,Complex.zero_re] at hne; exact lt_irrefl _ hne
  have hd' := hd A hl hr
  rw [ht,div_self hz,one_smul] at hd'
  have hb := (pairing_bound A (F A - Q)).trans
    (mul_le_mul_of_nonneg_left hd' (norm_nonneg _))
  rw [pairing,ha,Matrix.mul_sub,hr,trace_sub,Complex.sub_re,ht] at hb
  rw [he,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hs
  have hf := tr_prod_pos (posSemidef_conjTranspose_mul_self V) hs
  change 0 ≤ (A*(F A - (μ*μ) • A)).trace.re at hf
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,
    smul_eq_mul] at hf
  have hi : ‖A‖^2=(A*A).trace.re := by rw [HS.sq_trace,ha]
  change (μ^2-σ)*‖A‖^2 ≤ _
  rw [← hi] at hf
  linarith only [hf,hb]

theorem rectangular_moments (hp : Projection P) (hq : Projection Q)
    (hl : P*V=V) (hr : V*Q=V)
    (hn : ‖V‖^2=Q.trace.re) (hne : 0 < Q.trace.re)
    (hs : (F (Vᴴ*V) - (F V)ᴴ*F V).PosSemidef) (he : F V=μ • V)
    (hd : ∀ X, Q*X=X → X*Q=X →
      ‖F X - (X.trace / Q.trace) • Q‖ ≤ σ * ‖X‖) :
    (μ^2-σ)*‖Vᴴ*V‖^2 ≤ Q.trace.re ∧ (μ^2-σ)*Q.trace.re ≤ P.trace.re := by
  have h1 := moment_bound hq hr hn hne hs he hd
  refine ⟨h1,?_⟩
  rcases le_total (μ^2-σ) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hne.le).trans hp.tr_nonneg
  have h2 := moment_cauchy hp hl
  rw [hn] at h2
  apply (mul_le_mul_iff_of_pos_right hne).mp
  linarith only [mul_le_mul_of_nonneg_left h2 h,
    mul_le_mul_of_nonneg_left h1 hp.tr_nonneg]

end LinearTest.Internal.Improvement
