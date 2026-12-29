import Recovery.AlgebraProjection

/-! # Discrete diagonal reweighting

One step of the low off-diagonal cost argument in Alekseev–Liu–Thom,
Lemma 3.4. Multiplying one block by two forces an increase in its
occupied trace unless that block almost commutes with the range
projection. This form uses no differentiation or integration.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {P Q E : Matrix n n ℂ}

def leakage (E P : Matrix n n ℂ) := (E*P).trace.re - (E*P*E*P).trace.re

theorem leakage_le (he : Projection E) (hp : Projection P) :
    leakage E P ≤ (E*P).trace.re := by
  apply sub_le_self
  have h := sq_nonneg ‖E*P*E‖
  rw [HS.sq_trace,conjTranspose_mul,conjTranspose_mul,hp.herm,he.herm] at h
  simp only [← Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc _ E E,he.square,trace_mul_comm _ E] at h
  simp only [← Matrix.mul_assoc,he.square] at h
  exact h

theorem double_gain (he : Projection E) (hp : Projection P) (hq : Projection Q)
    (h : Q*((1+E)*P)=(1+E)*P) :
    3 * leakage E P ≤ 4 * ((E*Q).trace.re - (E*P).trace.re) := by
  let W := (1+E)*P*E
  have hqw : Q*W=W := by unfold W;rw [← Matrix.mul_assoc,h]
  have hwe : W*E=W := by unfold W;rw [Matrix.mul_assoc,he.square]
  have hwq : Wᴴ*Q=Wᴴ := by
    simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hqw
  have hew : E*Wᴴ=Wᴴ := by
    simpa only [conjTranspose_mul,he.herm] using congrArg conjTranspose hwe
  have ht : W.trace.re = 2*(E*P).trace.re := by
    rw [show W=P*E+E*P*E by rw [show W = (1+E)*P*E from rfl,Matrix.add_mul,
      Matrix.one_mul,Matrix.add_mul],trace_add,Complex.add_re,
      trace_mul_comm P E,trace_mul_comm (E*P) E,← Matrix.mul_assoc,he.square]
    ring
  have ht' : (Wᴴ).trace.re = W.trace.re := by rw [trace_conjTranspose,Complex.star_def,Complex.conj_re]
  have hs : (Wᴴ*W).trace.re = (E*P).trace.re + 3*(E*P*E*P).trace.re := by
    have h1 : (1+E)*(1+E) = 1 + E + E + E := by
      rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,he.square,add_assoc (1+E)]
    have h2 : Wᴴ * W = E*P*((1+E)*(1+E))*P*E := by
      unfold W
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_add,conjTranspose_one,
        he.herm,hp.herm]
      simp only [Matrix.mul_assoc]
    rw [h2,h1]
    simp only [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,trace_add,Complex.add_re]
    rw [Matrix.mul_assoc E P P,hp.square,trace_mul_comm (E*P) E,← Matrix.mul_assoc E E,
      he.square,trace_mul_comm (E*P*E*P) E,← Matrix.mul_assoc E (E*P*E) P,
      ← Matrix.mul_assoc E (E*P) E,← Matrix.mul_assoc E E P,he.square]
    ring
  have h0 := sq_nonneg ‖(Q*E+Q*E)-W‖
  rw [HS.sq_trace,conjTranspose_sub,conjTranspose_add,conjTranspose_mul,hq.herm,he.herm] at h0
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,hwq,hwe,
    Matrix.mul_assoc E Q W,hqw,Matrix.mul_assoc E Q (Q*E),← Matrix.mul_assoc Q Q E,
    hq.square,trace_sub,trace_add,Complex.sub_re,Complex.add_re,hs] at h0
  have hx : (E*(Q*E)).trace.re = (E*Q).trace.re := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ E,← Matrix.mul_assoc,he.square]
  have hy : (E*W).trace.re = 2*(E*P).trace.re := by rw [trace_mul_comm,hwe,ht]
  have hz : (Wᴴ*E).trace.re = 2*(E*P).trace.re := by rw [trace_mul_comm,hew,ht',ht]
  have hd : (Wᴴ*(Q*E)).trace.re = 2*(E*P).trace.re := by rw [← Matrix.mul_assoc,hwq,hz]
  simp only [hx,hy,hz,hd] at h0
  unfold leakage
  linarith only [h0]

end LinearTest.Internal.Improvement
