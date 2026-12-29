import Recovery.AlgebraProjection

/-! # Removing projections of high potential

For a quadratic form bounded above on all contractions, signs may be chosen
as the disjoint projections are removed. The parallelogram identity ensures
that at least one of the two choices increases the potential sufficiently.
This gives a dimension-independent exceptional trace bound. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {φ : Matrix n n ℂ → ℝ}

def Quadratic (φ : Matrix n n ℂ → ℝ) : Prop :=
  φ 0 = 0 ∧ ∀ A B, φ (A+B) + φ (A-B) = 2*(φ A + φ B)

private theorem strip_step {R : Matrix n n ℂ} (hr : Projection R)
    (hφ : Quadratic φ) {b : ℝ} (hb : ∀ A, (∀ Y : Matrix n n ℂ, ‖A*Y‖ ≤ 1 * ‖Y‖) → φ A ≤ b) (η : ℝ)
    (m : ℕ) (S A : Matrix n n ℂ) (hm : S.trace.re < m)
    (hs : Projection S) (hsr : S*R=S) (ha : Aᴴ=A) (haa : A*A=R-S) (has : A*S=0)
    (hscore : η * (mass R - mass S) ≤ φ A) :
    ∃ U, Projection U ∧ U*R=U ∧ η * (mass R - mass U) ≤ b ∧
      ∀ P, Projection P → P*U=P → φ P ≤ η * mass P := by
  induction m generalizing S A with
  | zero =>
    rw [Nat.cast_zero] at hm
    exact False.elim ((not_lt.mpr hs.tr_nonneg) hm)
  | succ m ih =>
    by_cases hgood : ∀ P, Projection P → P*S=P → φ P ≤ η * mass P
    · exact ⟨S,hs,hsr,hscore.trans (hb A ((hs.sub hr hsr).contraction (by rw [ha,haa]))),
        hgood⟩
    push_neg at hgood
    obtain ⟨P,hp,hps,hbad⟩ := hgood
    have hne : P ≠ 0 := by
      intro h
      rw [h,hφ.1] at hbad
      simp [mass] at hbad
    have ht : (S-P).trace.re < m := by
      rw [trace_sub,Complex.sub_re]
      rw [Nat.cast_succ] at hm
      linarith only [hp.tr_ge_one hne,hm]
    have hh : (S-P)*R=S-P := by rw [Matrix.sub_mul,hsr,Projection.trans hps hsr]
    have hap : A*P=0 :=
      calc A*P = A*(S*P) := by rw [hp.reverse hs hps]
           _ = 0 := by rw [← Matrix.mul_assoc,has,Matrix.zero_mul]
    have hpa : P*A=0 := by
      simpa only [conjTranspose_mul,hp.herm,ha,conjTranspose_zero] using
        congrArg conjTranspose hap
    by_cases hplus : η * (mass R - mass (S-P)) ≤ φ (A+P)
    · apply ih (S-P) (A+P) ht (hp.sub hs hps) hh _ _ _ hplus
      · rw [conjTranspose_add,ha,hp.herm]
      · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,haa,hap,hpa,hp.square]
        abel
      · rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,has,hap,hps,hp.square]
        abel
    · have hminus : η * (mass R - mass (S-P)) ≤ φ (A-P) := by
        rw [mass_sub] at hplus ⊢
        linarith only [hscore,hbad,hplus,hφ.2 A P]
      apply ih (S-P) (A-P) ht (hp.sub hs hps) hh _ _ _ hminus
      · rw [conjTranspose_sub,ha,hp.herm]
      · rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,haa,hap,hpa,hp.square]
        abel
      · rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,has,hap,hps,hp.square]
        abel

theorem strip {R : Matrix n n ℂ} (hr : Projection R) (hφ : Quadratic φ)
    {b : ℝ} (hb : ∀ A, (∀ Y : Matrix n n ℂ, ‖A*Y‖ ≤ 1 * ‖Y‖) → φ A ≤ b) (η : ℝ) :
    ∃ U, Projection U ∧ U*R=U ∧ η * (mass R - mass U) ≤ b ∧
      ∀ P, Projection P → P*U=P → φ P ≤ η * mass P := by
  obtain ⟨m,hm⟩ := exists_nat_gt R.trace.re
  exact strip_step hr hφ hb η m R 0 hm hr hr.square (by simp) (by simp) (by simp)
    (by rw [sub_self,mul_zero,hφ.1])

end LinearTest.Internal.Improvement
