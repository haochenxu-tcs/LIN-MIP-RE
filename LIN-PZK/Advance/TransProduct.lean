import Advance.TransPolar

/-! High rectangular modes compose. The lower bound comes from overlap
inside the common block. We do not assume that the two polar supports
coincide, or that their product is a partial isometry. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
    {P Q R X Z : Matrix n n ℂ} {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : ℝ}

omit [DecidableEq n] in
/-- Inclusion-exclusion in trace units, without commutativity. -/
theorem trace_overlap_lower (hp : Projection P) (hq : Projection Q) (hr : Projection R)
    (hpq : P*Q=P) (hrq : R*Q=R) :
    P.trace.re + R.trace.re - Q.trace.re ≤ (P*R).trace.re := by
  have hh : 0 ≤ ((Q-P)*(Q-R)).trace.re := by
    rw [(hp.sub hq hpq).overlap (hr.sub hq hrq)]
    exact sq_nonneg _
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hq.square,hr.reverse hq hrq,hpq,
    trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re] at hh
  linarith only [hh]

omit [DecidableEq n] in
theorem product_overlap_lower (hq : Projection Q)
    (hxq : X*Q=X) (hzq : Z*Q=Z) (hx : Projection (Xᴴ*X)) (hz : Projection (Zᴴ*Z))
    (ht : (1-2*ρ) * Q.trace.re ≤ (Xᴴ*X).trace.re)
    (hu : (1-2*ρ) * Q.trace.re ≤ (Zᴴ*Z).trace.re) :
    (1-4*ρ) * Q.trace.re ≤ ‖X * Zᴴ‖^2 := by
  have h := trace_overlap_lower hx hq hz (by rw [Matrix.mul_assoc,hxq])
    (by rw [Matrix.mul_assoc,hzq])
  rw [HS.sq_trace,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    trace_mul_comm Z,← Matrix.mul_assoc,Matrix.mul_assoc (Xᴴ*X)]
  linarith only [h,ht,hu]

theorem product_displacement (v : J → unitaryGroup n ℂ) (b : ℕ)
    (hx : Projection (Xᴴ*X)) (hz : Projection (Zᴴ*Z))
    (he : Cheeger.energy (lazyMatrix v ^ b) X ≤ 36*ρ*Q.trace.re)
    (he' : Cheeger.energy (lazyMatrix v ^ b) Z ≤ 36*ρ*Q.trace.re) :
    ‖(lazyMatrix v ^ b) (X*Zᴴ) - X*Zᴴ‖^2 ≤ 288*ρ*Q.trace.re := by
  have hl : OpBound X 1 := hx.contraction rfl
  have hr : OpBound Zᴴ 1 :=
    (range_proj hz).contraction (by rw [conjTranspose_conjTranspose])
  have h := rank_product v b hl hr
  rw [energy_star (power_channel _ _)] at h
  linarith only [h,he,he']

omit [DecidableEq n] in
theorem small_impossible {A : Matrix n n ℂ}
    (hρ : ρ ≤ 1/1024) (hq : 0 < Q.trace.re)
    (hl : (1-4*ρ) * Q.trace.re ≤ ‖A‖^2)
    (hd : ‖F A-A‖^2 ≤ 288*ρ*Q.trace.re)
    (hs : ‖F A‖ ≤ ρ*‖A‖) : False := by
  have hh : 3/4 * ‖A‖ ≤ ‖F A-A‖ := by
    rw [norm_sub_rev]
    linarith only [norm_sub_norm_le A (F A),hs,
      mul_le_mul_of_nonneg_right (show ρ ≤ 1/4 by linarith only [hρ]) (norm_nonneg A)]
  linarith only [hl,hd,pow_le_pow_left₀ (by positivity) hh 2,
    mul_le_mul_of_nonneg_right hρ hq.le,hq]

theorem high_trans (v : J → unitaryGroup n ℂ) (b : ℕ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/1024)
    (hp : Projection P) (hq : Projection Q) (hr : Projection R)
    (hp' : 0 < P.trace.re) (hq' : 0 < Q.trace.re) (hr' : 0 < R.trace.re)
    (hPQ : P.trace.re ≤ Q.trace.re → PolarControl (lazyMatrix v ^ b) ρ P Q)
    (hQP : Q.trace.re ≤ P.trace.re → PolarControl (lazyMatrix v ^ b) ρ Q P)
    (hQR : Q.trace.re ≤ R.trace.re → PolarControl (lazyMatrix v ^ b) ρ Q R)
    (hRQ : R.trace.re ≤ Q.trace.re → PolarControl (lazyMatrix v ^ b) ρ R Q)
    (h1 : HighPair (lazyMatrix v ^ b) ρ P Q) (h2 : HighPair (lazyMatrix v ^ b) ρ Q R)
    (hsmall : ¬HighPair (lazyMatrix v ^ b) ρ P R →
      ∀ A, P*A=A → A*R=A → ‖(lazyMatrix v ^ b) A‖ ≤ ρ*‖A‖) :
    HighPair (lazyMatrix v ^ b) ρ P R := by
  have hf := power_channel v b
  have hs := rank_walk_schwarz v b
  have h4 : ρ ≤ 1/4 := by linarith only [hρ']
  obtain ⟨X,hxp,hxq,hx,ht,he⟩ := h1.transfer hf hs hρ h4 hp hq hp' hq' hPQ hQP
  obtain ⟨Z,hzr,hzq,hz,hu,he'⟩ :=
    (h2.symm hf hq hr).transfer hf hs hρ h4 hr hq hr' hq' hRQ hQR
  have hl := product_overlap_lower hq hxq hzq hx hz ht hu
  have hd := product_displacement v b hx hz he he'
  by_contra hn
  apply small_impossible hρ' hq' hl hd
  apply hsmall hn
  · rw [← Matrix.mul_assoc,hxp]
  · have hrz : Zᴴ*R=Zᴴ := by
      simpa only [conjTranspose_mul,hr.herm] using congrArg conjTranspose hzr
    rw [Matrix.mul_assoc,hrz]

end LinearTest.Internal.Improvement
