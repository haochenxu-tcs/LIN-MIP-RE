import Advance.RankKraus

/-! A product estimate for all lazy powers, in unnormalized Frobenius units. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Adjoint Center
open scoped BigOperators
attribute [local instance] Matrix.frobeniusNormedSpace

theorem rank_act_product (u : unitaryGroup n ℂ) {X Y : Matrix n n ℂ}
    (hx : OpBound X 1) (hy : OpBound Y 1) :
    ‖act u (X*Y) - X*Y‖^2 ≤ 2 * (‖act u X-X‖^2 + ‖act u Y-Y‖^2) := by
  have h : act u (X*Y) = act u X * act u Y := by
    simp only [act,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (u⁻¹).val u.val,show (u⁻¹).val*u.val=1 from u.property.1,
      Matrix.one_mul]
  have hh := norm_sub_le_norm_sub_add_norm_sub (act u X * act u Y) (act u X * Y) (X*Y)
  rw [← Matrix.mul_sub,← Matrix.sub_mul] at hh
  have h1 := hh.trans (add_le_add (opBound_act u hx _) (hy.right _))
  rw [one_mul,one_mul] at h1
  rw [h]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2,
    sq_nonneg (‖act u X-X‖-‖act u Y-Y‖)]

theorem rank_kraus_energy (w : J → unitaryGroup n ℂ)
    {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hw : ∀ A, H A = mean (fun i => act (w i) A)) (X : Matrix n n ℂ) :
    (𝔼 i, ‖act (w i) X - X‖^2) = 2 * Cheeger.energy H X := by
  have he (i : J) : ‖act (w i) X - X‖^2 =
      2 * (‖X‖^2 - (Xᴴ * act (w i) X).trace.re) := by
    have hn : ‖act (w i) X‖ = ‖X‖ := by rw [act,HS.right,HS.left]
    have hp := pair_symm (act (w i) X) X
    unfold pair at hp
    rw [HS.sq_trace,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re,
      ← HS.sq_trace,← HS.sq_trace,hp,hn]
    ring
  simp only [he,← mul_expect,expect_sub_distrib,Fintype.expect_const]
  rw [Cheeger.energy,hw,Matrix.mul_sub,trace_sub,Complex.sub_re,HS.sq_trace,
    mean,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,Matrix.mul_sum,trace_sum,
    Complex.re_sum,expect_eq_sum_div_card,card_univ,div_eq_inv_mul]

theorem rank_product (v : J → unitaryGroup n ℂ) (b : ℕ) {X Y : Matrix n n ℂ}
    (hx : OpBound X 1) (hy : OpBound Y 1) :
    ‖(lazyMatrix v ^ b) (X*Y) - X*Y‖^2 ≤
      4 * (Cheeger.energy (lazyMatrix v ^ b) X + Cheeger.energy (lazyMatrix v ^ b) Y) := by
  obtain ⟨I,hI,hN,w,hw⟩ := rank_kraus v b
  rw [hw,mean_sub]
  refine (sq_mean_le _).trans ?_
  have hh := expect_le_expect (s:=univ) (fun i _ => rank_act_product (w i) hx hy)
  rw [← mul_expect,expect_add_distrib,rank_kraus_energy w hw X,rank_kraus_energy w hw Y] at hh
  exact hh.trans_eq (by ring)

end LinearTest.Internal.Improvement
