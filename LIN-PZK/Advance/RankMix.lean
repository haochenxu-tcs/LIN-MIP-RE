import Advance.RankPower
import Advance.RankBimodule

/-! Uniform scalar convergence on each square diagonal block. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

variable {v : J → unitaryGroup n ℂ} {X : Matrix n n ℂ}

omit [DecidableEq n] in
theorem rank_center_le (hp : Projection P) (hx : P*X=X) :
    ‖X - (X.trace/P.trace) • P‖^2 ≤ ‖X‖^2 := by
  let c := X.trace / P.trace
  let C := c • P
  have hz : (Cᴴ * (X-C)).trace = 0 := by
    unfold C
    rw [conjTranspose_smul,hp.herm,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.mul_smul,hx,hp.square,trace_smul,trace_sub,trace_smul]
    by_cases he : P.trace=0
    · simp [c,he]
    · rw [smul_eq_mul c P.trace,show c*P.trace=X.trace from div_mul_cancel₀ _ he,
        sub_self,smul_zero]
  have hz' : ((X-C)ᴴ*C).trace=0 := by
    have he := congrArg star hz
    rwa [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,star_zero] at he
  have h : ‖X‖^2 = ‖X-C‖^2 + ‖C‖^2 := by
    conv_lhs => rw [← sub_add_cancel X C]
    rw [HS.sq_trace,HS.sq_trace,HS.sq_trace,conjTranspose_add,Matrix.add_mul,
      Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_add,hz,hz',zero_add,add_zero,
      Complex.add_re]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h.symm

omit [DecidableEq n] in
theorem rank_center_trace (X P : Matrix n n ℂ) :
    (X - (X.trace/P.trace) • P).trace/P.trace=0 := by
  rw [trace_sub,trace_smul,smul_eq_mul]
  by_cases he : P.trace=0
  · simp [he]
  · rw [div_mul_cancel₀ _ he,sub_self,zero_div]

theorem rank_walk_mix {a : ℝ} (ha : a ≤ 1) (hp : Projection P)
    (hc : ∀ j, Commute (v j).val P)
    (hgap : ∀ A, P*A=A → A*P=A →
      a * ‖A - (A.trace / P.trace) • P‖^2 ≤ boundary v A)
    (hxl : P*X=X) (hxr : X*P=X) (b : ℕ) :
    ‖(lazyMatrix v ^ b) X - (X.trace/P.trace) • P‖^2 ≤ (1-a)^b * ‖X‖^2 := by
  let c := X.trace / P.trace
  induction b with
  | zero => simpa only [pow_zero,Module.End.one_apply,one_mul] using rank_center_le hp hxl
  | succ b ih =>
    let Y := (lazyMatrix v ^ b) X
    have hy : P*Y*P=Y := by
      unfold Y
      rw [← rank_walk_bimod v b hc hc,hxl,hxr]
    have hyl : P*Y=Y := calc
      _ = P*(P*Y*P) := by rw [hy]
      _ = Y := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.square,hy]
    have hyr : Y*P=Y := by rwa [hyl] at hy
    have he : a * ‖Y - c • P‖^2 ≤ boundary v (Y-c•P) := by
      have h := hgap (Y-c•P) (by rw [Matrix.mul_sub,hyl,Matrix.mul_smul,hp.square])
        (by rw [Matrix.sub_mul,hyr,Matrix.smul_mul,hp.square])
      have ht : (Y-c•P).trace/P.trace=0 := by
        have hC : c=Y.trace/P.trace := by
          unfold Y
          rw [(power_channel v b).trace]
        rw [hC,rank_center_trace]
      rwa [ht,zero_smul,sub_zero] at h
    have hd := rank_walk_drop v (Y-c•P)
    have hf : lazyMatrix v P = P := by simpa only [pow_one] using rank_walk_fixed v 1 hc
    rw [map_sub,map_smul,hf] at hd
    rw [pow_succ' (lazyMatrix v) b,Module.End.mul_apply,pow_succ' (1-a) b,mul_assoc]
    change ‖lazyMatrix v Y-c•P‖^2 ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ha))
    change ‖lazyMatrix v Y-c•P‖^2 ≤ (1-a) * ‖Y-c•P‖^2
    linarith only [he,hd]

end LinearTest.Internal.Improvement
