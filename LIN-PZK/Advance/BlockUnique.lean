import Advance.BlockOverlap
import Advance.RankProduct

/-! # Uniqueness test for high rectangular modes

For the powers of the edited walk there is no pair of orthogonal high
eigenvectors. The proof uses the product estimate for the same power,
not a multiplicativity hypothesis on an unknown limit.
-/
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

open Center
variable {ν : ℝ}

theorem high_nonorthogonal (v : J → unitaryGroup n ℂ) (b : ℕ)
    (hp : Projection P) (hq : Projection Q) (hne : 0 < Q.trace.re)
    (hle : P.trace.re ≤ Q.trace.re) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/1024)
    (hd : ∀ A, Q*A=A → A*Q=A →
      ‖(lazyMatrix v ^ b) A - (A.trace / Q.trace) • Q‖ ≤ ρ^4 * ‖A‖)
    (hc : PolarControl (lazyMatrix v ^ b) ρ P Q)
    (hV : P*V=V) (hV' : V*Q=V) (hv : ‖V‖^2=Q.trace.re)
    (he : (lazyMatrix v ^ b) V=μ • V) (hm : 1-ρ ≤ μ)
    (hW : P*W=W) (hW' : W*Q=W) (hw : ‖W‖^2=Q.trace.re)
    (he' : (lazyMatrix v ^ b) W=ν • W) (hm' : 1-ρ ≤ ν) :
    (Vᴴ*W).trace ≠ 0 := by
  intro h0
  let H := lazyMatrix v ^ b
  obtain ⟨hk,X,hx,_,hxq,_,hxv⟩ := hc μ V hV hV' hv he hm
  obtain ⟨_,Z,hz,_,hzq,hs,hzw⟩ := hc ν W hW hW' hw he' hm'
  have h1 : OpBound Xᴴ 1 := hp.contraction (by rw [conjTranspose_conjTranspose,hx])
  have h2 : OpBound Z 1 := fun T => by rw [one_mul];exact contract_left hs T
  have h3 : Cheeger.energy H X ≤ 18*ρ*Q.trace.re := by
    rw [← hv]
    exact energy_polar (power_channel v b) (rank_walk_schwarz v b) he hm (by rwa [hv])
  have h4 : Cheeger.energy H Z ≤ 18*ρ*Q.trace.re := by
    rw [← hw]
    exact energy_polar (power_channel v b) (rank_walk_schwarz v b) he' hm' (by rwa [hw])
  have h5 : ‖H (Xᴴ*Z)-Xᴴ*Z‖^2 ≤ 144*ρ*Q.trace.re := by
    have hh := rank_product v b h1 h2
    rw [energy_star (power_channel v b)] at hh
    change _ ≤ 4 * (Cheeger.energy H X + Cheeger.energy H Z) at hh
    linarith only [hh,h3,h4]
  have hl : Q*(Xᴴ*Z)=Xᴴ*Z := by
    have hqX : Q*Xᴴ=Xᴴ := by
      simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hxq
    rw [← Matrix.mul_assoc,hqX]
  have hr : Xᴴ*Z*Q=Xᴴ*Z := by rw [Matrix.mul_assoc,hzq]
  have ht := overlap_lower hp hx hz
  have hz' : ‖Z‖^2 ≤ Q.trace.re := by rw [HS.sq_trace,trace_mul_comm,hz];exact hle
  have hu := overlap_upper hq hne hd hρ (by linarith only [hρ']) hl hr
    (ht.le.trans hle) (overlap_small hv hz' hxv hzw h0) h5
  linarith only [ht,hk,hu,mul_le_mul_of_nonneg_right hρ' hne.le,hne]

end LinearTest.Internal.Improvement
