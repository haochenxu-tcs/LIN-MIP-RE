import Advance.BlockExpand

/-! # A one-step compression inequality for ALT Lemma 4.2 -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}

variable {Q : Matrix n n ℂ}

theorem Projection.pyth (hq : Projection Q) (X : Matrix n n ℂ) :
    ‖X‖^2=‖Q*X‖^2 + ‖(1-Q)*X‖^2 := by
  rw [hq.mul_sq,(hq.sub Projection.one (Matrix.mul_one _)).mul_sq,HS.sq_trace,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  ring

theorem Projection.pyth_right (hq : Projection Q) (X : Matrix n n ℂ) :
    ‖X‖^2=‖X*Q‖^2 + ‖X*(1-Q)‖^2 := by
  rw [← norm_star_m X,← norm_star_m (X*Q),← norm_star_m (X*(1-Q)),conjTranspose_mul,
    conjTranspose_mul,hq.herm,conjTranspose_sub,hq.herm,conjTranspose_one]
  exact hq.pyth _

theorem remove_norm (hq : Projection Q) (hr : Projection R) (hi : R*Q=R)
    (A : Matrix n n ℂ) :
    ‖bracket A R‖^2 ≤ ‖bracket A Q‖^2 + ‖bracket (Q*A*Q) R‖^2 := by
  have hi' := hr.reverse hq hi
  have h0 : (1-Q)*Q=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hq.square,sub_self]
  have h1 : (1-Q)*R=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hi',sub_self]
  have h2 : Q*bracket A R*Q = bracket (Q*A*Q) R := by
    have he (Z : Matrix n n ℂ) : R * (Q*Z)=R*Z := by rw [← Matrix.mul_assoc,hi]
    have hf (Z : Matrix n n ℂ) : Q * (R*Z)=R*Z := by rw [← Matrix.mul_assoc,hi']
    simp only [bracket,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hi,hi',he,hf]
  have h3 : (1-Q)*bracket A R=(1-Q)*bracket A Q*R := by
    unfold bracket
    rw [Matrix.mul_sub,← Matrix.mul_assoc (1-Q) R,h1,Matrix.zero_mul,sub_zero,
      Matrix.mul_sub,← Matrix.mul_assoc (1-Q) Q,h0,Matrix.zero_mul,sub_zero,
      Matrix.mul_assoc (1-Q) (A*Q),Matrix.mul_assoc A Q,hi']
  have h4 : Q*bracket A R*(1-Q)=R*(Q*bracket A Q) := by
    have he (Z : Matrix n n ℂ) : R * (Q*Z)=R*Z := by rw [← Matrix.mul_assoc,hi]
    have hf (Z : Matrix n n ℂ) : Q * (R*Z)=R*Z := by rw [← Matrix.mul_assoc,hi']
    simp only [bracket,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc,hi,hi',he,hf]
    abel
  have h5 := contract_right (C:=R)
    (by rw [hr.herm,hr.square];exact (hr.sub Projection.one (Matrix.mul_one _)).pos)
    ((1-Q)*bracket A Q)
  have h6 := hr.bound (Q*bracket A Q)
  rw [one_mul] at h6
  rw [hq.pyth (bracket A R),hq.pyth_right,hq.pyth (bracket A Q),h2,h3,h4]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h5 2,
    pow_le_pow_left₀ (norm_nonneg _) h6 2]

def compressedBoundary (w : J → unitaryGroup n ℂ) (Q P : Matrix n n ℂ) :=
  (∑ j, ‖bracket (Q*(w j).val*Q) P‖^2) / Fintype.card J / 4

theorem remove_boundary (w : J → unitaryGroup n ℂ)
    (hq : Projection Q) (hp : Projection P) (hi : P*Q=P) :
    boundary w (Q-P) ≤ boundary w Q + compressedBoundary w Q P := by
  have hr := hp.sub hq hi
  have ht : (Q-P)*Q=Q-P := by rw [Matrix.sub_mul,hq.square,hi]
  rw [boundary_raw,boundary_raw,raw,raw,compressedBoundary,← add_div,← add_div,
    ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  have h := remove_norm hq hr ht (w j).val
  have he : bracket (Q*(w j).val*Q) (Q-P) = - bracket (Q*(w j).val*Q) P := by
    unfold bracket
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc _ Q Q,hq.square,← Matrix.mul_assoc Q,
      ← Matrix.mul_assoc Q,hq.square]
    abel
  rw [he,norm_neg] at h
  exact h

end LinearTest.Internal.Improvement
