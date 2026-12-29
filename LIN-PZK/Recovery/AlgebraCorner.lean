import Recovery.AlgebraIsometry

/-! # Unitary completion on a corner, estimate (3.12) -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ}

theorem corner_unitary (hq : Projection Q) (u : unitaryGroup n ℂ) :
    ∃ V : Matrix n n ℂ, Vᴴ*V=Q ∧ V*Vᴴ=Q ∧ V*Q=V ∧ Q*V=V ∧
      ‖V-Q*u.val‖^2 ≤ ‖bracket u.val Q‖^2 ∧
      ‖u.val*Q-V‖^2 ≤ ‖bracket u.val Q‖^2 := by
  let Y := u.val*Q
  have hi : Yᴴ*Y=Q := by
    unfold Y
    rw [conjTranspose_mul,hq.herm,Matrix.mul_assoc,← Matrix.mul_assoc u.valᴴ,
      show u.valᴴ*u.val=1 from u.property.1,Matrix.one_mul,hq.square]
  have hy : Projection (Yᴴ*Y) := hi.symm ▸ hq
  have hp := range_proj hy
  have hr : (Y*Yᴴ).rank=Q.rank := by
    apply Nat.cast_injective (R:=ℝ)
    rw [← hp.trace_rank,← hq.trace_rank,trace_mul_comm,hi]
  obtain ⟨V,hv,hv',hd⟩ := replace_range hp hq hr (Y:=Y) rfl
  rw [hi] at hv
  have hs : Projection (Vᴴ*V) := hv.symm ▸ hq
  have hl : V*Q=V := by rw [← hv,partial_eq hs]
  have ht : Q*V=V := by rw [← hv',partial_right hs]
  have he : ‖Y*Yᴴ-Q‖^2 = ‖bracket u.val Q‖^2 := by
    rw [← HS.right u,Matrix.sub_mul]
    have hh : Y*Yᴴ*u.val=Y := by
      unfold Y
      rw [conjTranspose_mul,hq.herm,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
        show u.valᴴ*u.val=1 from u.property.1,Matrix.mul_one,hq.square]
    rw [hh];rfl
  rw [he] at hd
  have h0 (X : Matrix n n ℂ) :
      ‖V-X‖^2=‖V‖^2+‖X‖^2-2*(Vᴴ*X).trace.re := by
    have h := pairing_symm V X
    unfold pairing at h
    rw [HS.sq_trace,HS.sq_trace,HS.sq_trace,conjTranspose_sub,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,
      Complex.sub_re,Complex.sub_re,Complex.sub_re,h]
    ring
  have h1 : (Vᴴ*(Q*u.val)).trace=(Vᴴ*(u.val*Q)).trace := by
    have h2 : Vᴴ*Q=Vᴴ := by
      simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose ht
    have h3 : Q*Vᴴ=Vᴴ := by
      simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hl
    rw [← Matrix.mul_assoc,h2,← Matrix.mul_assoc,trace_mul_comm _ Q,
      ← Matrix.mul_assoc,h3]
  refine ⟨V,hv,hv',hl,ht,?_,by rw [norm_sub_rev];exact hd⟩
  unfold Y at hd
  rw [h0,HS.left] at hd
  rw [h0,HS.right,h1]
  exact hd

end LinearTest.Internal.Improvement
