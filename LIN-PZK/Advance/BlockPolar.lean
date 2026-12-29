import Advance.BlockComplete
import Advance.BlockMoment

/-! # One polar test for both regimes of rectangular eigenvalues

For a singular value s and a scale c ≥ 0 the difference
2 s − 3 c s² + c³ s⁴ is s(cs+2)(cs−1)². Applying this one inequality
at c=1 and c=ρ/2 avoids introducing a clipped singular-value matrix.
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

theorem polar_test (hp : Projection P) (hq : Projection Q)
    (hle : P.trace.re ≤ Q.trace.re)
    (hl : P*V=V) (hr : V*Q=V) :
    ∃ X : Matrix n n ℂ, X*Xᴴ=P ∧ P*X=X ∧ X*Q=X ∧
      (1-Xᴴ*X).PosSemidef ∧ ∀ c : ℝ, 0 ≤ c →
      3*c*‖V‖^2 - c^3 * ‖Vᴴ*V‖^2 ≤ 2 * pairing X V := by
  have ht := posSemidef_conjTranspose_mul_self V
  let U := ht.isHermitian.eigenvectorUnitary
  let t := ht.isHermitian.eigenvalues
  let s := fun i => Real.sqrt (t i)
  let R := diagOp U s
  have he : Vᴴ*V=diagOp U t := ht.isHermitian.spectral_theorem
  have hn (i) : s i * s i = t i := Real.mul_self_sqrt (ht.eigenvalues_nonneg i)
  have hR : Rᴴ=R := (diag_pos U (t:=s) (fun _ => Real.sqrt_nonneg _)).isHermitian.eq
  have hsq : R*R=Vᴴ*V := by
    rw [he,show R=diagOp U s from rfl,diag_mul]
    exact congrArg (diagOp U) (funext hn)
  obtain ⟨X,hx,hi,hv⟩ := rectangular_polar hp hq hle hl hr hR hsq
  have hx' : Projection ((Xᴴ)ᴴ*Xᴴ) := by rw [conjTranspose_conjTranspose,hx];exact hp
  have hx'' : Projection (Xᴴ*X) := by
    simpa only [conjTranspose_conjTranspose] using range_proj hx'
  refine ⟨X,hx,by rw [← hx,partial_right hx''],hi,
    (hx''.sub Projection.one (Matrix.mul_one _)).pos,fun c hc => ?_⟩
  have ha : (Vᴴ*V)ᴴ=Vᴴ*V := ht.isHermitian.eq
  rw [pairing,hv,HS.sq_trace,HS.sq_trace,ha,he,diag_mul,diag_trace,diag_trace,
    show R=diagOp U s from rfl,diag_trace,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← hn i]
  have hsi : 0 ≤ s i := Real.sqrt_nonneg _
  linarith only [show 0 ≤ s i * (c*s i+2)*(c*s i-1)^2 by positivity]

theorem high_polar (hp : Projection P) (hq : Projection Q)
    (hle : P.trace.re ≤ Q.trace.re)
    (hl : P*V=V) (hr : V*Q=V)
    (hn : ‖V‖^2=Q.trace.re)
    (h1 : (μ^2-σ)*‖Vᴴ*V‖^2 ≤ Q.trace.re)
    (h2 : (μ^2-σ)*Q.trace.re ≤ P.trace.re)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hs : σ ≤ ρ^2) (hm : 1-ρ ≤ μ) :
    (1-2*ρ)*Q.trace.re ≤ P.trace.re ∧
    ∃ X : Matrix n n ℂ, X*Xᴴ=P ∧ P*X=X ∧ X*Q=X ∧
      (1-Xᴴ*X).PosSemidef ∧ ‖V-X‖^2 ≤ 4*ρ*Q.trace.re := by
  have hc : 1-2*ρ ≤ μ^2-σ := by
    linarith only [hs,pow_le_pow_left₀ (by linarith only [hρ'] : 0 ≤ 1-ρ) hm 2]
  have hb : 1 ≤ (1+4*ρ)*(μ^2-σ) := by
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1+4*ρ),
      mul_le_mul_of_nonneg_left hρ' hρ.le]
  have h4 : ‖Vᴴ*V‖^2 ≤ (1+4*ρ)*Q.trace.re := by
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖Vᴴ*V‖),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+4*ρ)]
  obtain ⟨X,hx,hL,hR,hc',hd⟩ := polar_test hp hq hle hl hr
  refine ⟨(mul_le_mul_of_nonneg_right hc hq.tr_nonneg).trans h2,X,hx,hL,hR,hc',?_⟩
  have ht : ‖X‖^2=P.trace.re := by rw [HS.sq_trace,trace_mul_comm,hx]
  have he := hd 1 zero_le_one
  rw [pairing,hn] at he
  rw [norm_sub_sq_pair,ht,hn]
  linarith only [he,h4,hle]

end LinearTest.Internal.Improvement
