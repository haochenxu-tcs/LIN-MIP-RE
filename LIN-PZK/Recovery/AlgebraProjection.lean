import LinearTest.HilbertSchmidt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel

/-! # Finite matrix projections in the projection-improvement step -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] {P Q R A : Matrix n n ℂ}

structure Projection (P : Matrix n n ℂ) : Prop where
  herm : Pᴴ = P
  square : P * P = P

def mass (P : Matrix n n ℂ) : ℝ := P.trace.re / Fintype.card n

theorem mass_sub (P Q : Matrix n n ℂ) : mass (P-Q) = mass P - mass Q := by
  simp [mass,sub_div]

namespace Projection

theorem zero : Projection (0 : Matrix n n ℂ) := ⟨by simp,by simp⟩
theorem one [DecidableEq n] : Projection (1 : Matrix n n ℂ) := ⟨by simp,by simp⟩

theorem pos (h : Projection P) : P.PosSemidef := by
  simpa only [h.herm,h.square] using posSemidef_conjTranspose_mul_self P

theorem normSq (h : Projection P) : ‖P‖^2 = P.trace.re := by
  rw [HS.sq_trace,h.herm,h.square]

theorem tr_nonneg (h : Projection P) : 0 ≤ P.trace.re :=
  (sq_nonneg _).trans_eq h.normSq

theorem mass_nonneg (h : Projection P) : 0 ≤ mass P :=
  div_nonneg h.tr_nonneg (Nat.cast_nonneg _)

theorem tr_ge_one (h : Projection P) (hne : P ≠ 0) : 1 ≤ P.trace.re := by
  have hv := frobenius_norm_mul P P
  rw [h.square] at hv
  have hp := norm_pos_iff.mpr hne
  have h1 : 1 ≤ ‖P‖ := (mul_le_mul_iff_of_pos_left hp).mp (by simpa using hv)
  rw [← h.normSq]
  exact one_le_pow₀ h1

theorem reverse (hp : Projection P) (hq : Projection Q) (h : P * Q = P) : Q * P = P := by
  simpa only [conjTranspose_mul,hp.herm,hq.herm] using congrArg conjTranspose h

theorem trans (h : P * Q = P) (k : Q * R = Q) : P * R = P :=
  calc P * R = (P * Q) * R := by rw [h]
       _ = P := by rw [Matrix.mul_assoc,k,h]

theorem sub (hp : Projection P) (hq : Projection Q) (h : P*Q=P) : Projection (Q-P) := by
  refine ⟨by rw [conjTranspose_sub,hq.herm,hp.herm],?_⟩
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hq.square,h,hp.square,hp.reverse hq h,
    sub_self,sub_zero]

theorem mul_sq (hp : Projection P) (Y : Matrix n n ℂ) :
    ‖P*Y‖^2 = (Yᴴ * (P * Y)).trace.re := by
  rw [HS.sq_trace,conjTranspose_mul,hp.herm,Matrix.mul_assoc,← Matrix.mul_assoc P,hp.square]

theorem contraction [DecidableEq n] (hp : Projection P) (hA : Aᴴ*A=P) : ∀ Y : Matrix n n ℂ, ‖A*Y‖ ≤ 1 * ‖Y‖ := by
  intro Y
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := sq_nonneg ‖(1-P)*Y‖
  rw [(hp.sub one (Matrix.mul_one P)).mul_sq, Matrix.sub_mul,Matrix.one_mul, Matrix.mul_sub,
    trace_sub,Complex.sub_re] at h
  rw [HS.sq_trace,HS.sq_trace,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,hA]
  exact sub_nonneg.mp h

theorem bound [DecidableEq n] (hp : Projection P) : ∀ Y : Matrix n n ℂ, ‖P*Y‖ ≤ 1 * ‖Y‖ :=
  hp.contraction (by rw [hp.herm,hp.square])

theorem overlap (hp : Projection P) (hq : Projection Q) :
    (P*Q).trace.re = ‖P*Q‖^2 := by
  rw [hp.mul_sq,hq.herm,trace_mul_comm Q (P*Q), Matrix.mul_assoc,hq.square]

theorem overlap_le [DecidableEq n] (hp : Projection P) (hq : Projection Q) :
    (P*Q).trace.re ≤ Q.trace.re := by
  rw [hp.overlap hq, ← hq.normSq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [one_mul] using hp.bound Q

theorem distance (hp : Projection P) (hq : Projection Q) :
    ‖P-Q‖^2 = P.trace.re + Q.trace.re - 2*(P*Q).trace.re := by
  rw [HS.sq_trace,conjTranspose_sub,hp.herm,hq.herm,Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub,hp.square,hq.square,trace_sub,trace_sub,trace_sub,trace_mul_comm Q P,
    Complex.sub_re,Complex.sub_re,Complex.sub_re]
  ring

theorem trace_gap [DecidableEq n] (hp : Projection P) (hq : Projection Q) :
    |P.trace.re - Q.trace.re| ≤ ‖P-Q‖^2 := by
  have he := hq.overlap_le hp
  rw [trace_mul_comm Q P] at he
  rw [hp.distance hq]
  exact abs_le.mpr ⟨by linarith,by linarith [hp.overlap_le hq]⟩

end Projection

theorem gram_zero {m : Type} [Fintype m] {A : Matrix m n ℂ} (h : Aᴴ*A=0) : A = 0 := by
  have hr : ‖A‖^2 = 0 := by rw [HS.sq_trace,h];simp
  exact norm_eq_zero.mp (by nlinarith)

end LinearTest.Internal.Improvement
