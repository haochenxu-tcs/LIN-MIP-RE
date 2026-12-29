import Advance.BlockPolar

/-! # Detecting intermediate eigenvalues by contractions -/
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

theorem pairing_eigen (hf : Channel F) (he : F V=μ • V) (X : Matrix n n ℂ) :
    pairing V (F X) = μ * pairing V X := by
  rw [pairing,hf.adjoint,he,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    trace_smul,Complex.smul_re,smul_eq_mul,pairing]

theorem intermediate_defect (hf : Channel F) (he : F V=μ • V)
    (hn : ‖V‖^2=Q.trace.re) (hne : 0 < Q.trace.re)
    (hρ : 0 < ρ) (hm : ρ < |μ|) (hm' : ρ < 1-μ)
    (hx : ρ/2*Q.trace.re ≤ pairing W V) :
    ρ^6 * Q.trace.re ≤ 4 * ‖F (F W)-F W‖^2 := by
  have hh : pairing V (F (F W) - F W) = -(μ*(1-μ)*pairing W V) := by
    have hsub (A B) : pairing V (A-B) = pairing V A - pairing V B := by
      rw [pairing,pairing,pairing,Matrix.mul_sub,trace_sub,Complex.sub_re]
    rw [hsub,pairing_eigen hf he,pairing_eigen hf he,pairing_symm V W]
    ring
  have h0 : 0 ≤ 1-μ := hρ.le.trans hm'.le
  have h1 : 0 ≤ pairing W V := (by positivity : 0 ≤ ρ/2*Q.trace.re).trans hx
  have h2 := mul_le_mul (mul_le_mul hm.le hm'.le hρ.le (abs_nonneg _))
    hx (by positivity) (mul_nonneg (abs_nonneg _) h0)
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  simp only [mul_pow,sq_abs] at h3
  have h4 := pairing_sq V (F (F W)-F W)
  rw [hh,neg_sq,hn] at h4
  apply (mul_le_mul_iff_of_pos_left hne).mp
  linarith only [h3,h4]

theorem intermediate_test (hp : Projection P) (hq : Projection Q)
    (hle : P.trace.re ≤ Q.trace.re)
    (hl : P*V=V) (hr : V*Q=V)
    (hn : ‖V‖^2=Q.trace.re) (hne : 0 < Q.trace.re)
    (hf : Channel F) (he : F V=μ • V)
    (h1 : (μ^2-σ)*‖Vᴴ*V‖^2 ≤ Q.trace.re)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hs : σ ≤ ρ^4)
    (hm : ρ < |μ|) (hm' : ρ < 1-μ) :
    ∃ X : Matrix n n ℂ, X*Xᴴ=P ∧ P*X=X ∧ X*Q=X ∧
      ρ^6 * Q.trace.re ≤ 4 * ‖F (F X)-F X‖^2 := by
  have hs' : ρ^4 ≤ (ρ^2)/16 := by
    have hh := pow_le_pow_left₀ hρ.le hρ' 2
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ρ)]
  have hc : (ρ/2)^2 ≤ μ^2-σ := by
    have hh := pow_le_pow_left₀ hρ.le hm.le 2
    rw [sq_abs] at hh
    linarith only [hh,hs,hs',sq_nonneg ρ]
  have h4 := (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Vᴴ*V‖)).trans h1
  obtain ⟨X,hx,hL,hR,_,hd⟩ := polar_test hp hq hle hl hr
  refine ⟨X,hx,hL,hR,intermediate_defect hf he hn hne hρ hm hm' ?_⟩
  have hv := hd (ρ/2) (by positivity)
  rw [hn] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left h4 hρ.le]

end LinearTest.Internal.Improvement
