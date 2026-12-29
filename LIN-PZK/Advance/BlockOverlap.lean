import Advance.BlockEnergy

/-! # Two orthogonal high eigenvectors cannot have overlapping polar tests -/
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

variable {X Z : Matrix n n ℂ}

theorem split_add_sq {G : Type} [NormedAddCommGroup G] (x y : G) :
    ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
    sq_nonneg (‖x‖-‖y‖)]

theorem overlap_small (hv : ‖V‖^2=Q.trace.re) (hz : ‖Z‖^2 ≤ Q.trace.re)
    (hd : ‖V-X‖^2 ≤ 4*ρ*Q.trace.re) (hd' : ‖W-Z‖^2 ≤ 4*ρ*Q.trace.re)
    (h0 : (Vᴴ*W).trace=0) :
    ‖(Xᴴ*Z).trace‖^2 ≤ 16*ρ*Q.trace.re^2 := by
  have hh : (Xᴴ*Z).trace=((X-V)ᴴ*Z).trace + (Vᴴ*(Z-W)).trace := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,trace_sub,h0]
    abel
  rw [hh]
  rw [norm_sub_rev V X] at hd
  have h := trace_pair_sq V (Z-W)
  rw [hv,norm_sub_rev Z W] at h
  have hq : 0 ≤ Q.trace.re := (sq_nonneg _).trans_eq hv
  have h' := (trace_pair_sq (X-V) Z).trans (mul_le_mul hd hz (sq_nonneg _)
    ((sq_nonneg _).trans hd))
  linarith only [split_add_sq ((X-V)ᴴ*Z).trace (Vᴴ*(Z-W)).trace,h,h',
    mul_le_mul_of_nonneg_left hd' hq]

theorem scalar_component_sq (hq : Projection Q) (hne : 0 < Q.trace.re)
    (Y : Matrix n n ℂ)
    (h : ‖Y.trace‖^2 ≤ 16*ρ*Q.trace.re^2) :
    ‖(Y.trace / Q.trace) • Q‖^2 ≤ 16*ρ*Q.trace.re := by
  have ht : ‖Q.trace‖=Q.trace.re := by
    have he : Q.trace = (Q.trace.re : ℂ) := by
      apply Complex.ext
      · simp
      · rw [herm_trace_im hq.herm,Complex.ofReal_im]
    conv_lhs => rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hne]
  rw [norm_smul,norm_div,mul_pow,div_pow,hq.normSq,ht,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < Q.trace.re^2)]
  linarith only [mul_le_mul_of_nonneg_right h hne.le]

theorem overlap_lower (hp : Projection P) (hx : X*Xᴴ=P) (hz : Z*Zᴴ=P) :
    ‖Xᴴ*Z‖^2 = P.trace.re := by
  rw [HS.sq_trace,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc Zᴴ X,hx,trace_mul_comm _ Z,← Matrix.mul_assoc,hz,hp.square]

theorem overlap_upper (hq : Projection Q) (hne : 0 < Q.trace.re)
    (hd : ∀ A, Q*A=A → A*Q=A →
      ‖F A - (A.trace / Q.trace) • Q‖ ≤ ρ^4 * ‖A‖)
    (hr : 0 < ρ) (hr' : ρ ≤ 1)
    {Y : Matrix n n ℂ} (hl : Q*Y=Y) (hh : Y*Q=Y)
    (hY : ‖Y‖^2 ≤ Q.trace.re)
    (htrace : ‖Y.trace‖^2 ≤ 16*ρ*Q.trace.re^2)
    (hF : ‖F Y-Y‖^2 ≤ 144*ρ*Q.trace.re) :
    ‖Y‖^2 ≤ 612*ρ*Q.trace.re := by
  let C := (Y.trace/Q.trace) • Q
  have h1 : ‖C‖^2 ≤ 16*ρ*Q.trace.re := scalar_component_sq hq hne Y htrace
  have h2 : ‖F Y-C‖^2 ≤ ρ*Q.trace.re := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hd Y hl hh) 2
    rw [mul_pow,← pow_mul] at h
    exact h.trans (mul_le_mul (by simpa using
      (pow_le_pow_of_le_one hr.le hr' (by decide : 1 ≤ 4*2))) hY (sq_nonneg _) hr.le)
  have h3 := split_add_sq (Y-F Y) (F Y-C)
  rw [sub_add_sub_cancel,norm_sub_rev Y (F Y)] at h3
  have h4 := split_add_sq (Y-C) C
  rw [sub_add_cancel] at h4
  linarith only [h1,h2,h3,h4,hF]

end LinearTest.Internal.Improvement
