import Advance.BlockUnique

/-! # The high eigendirection in each rectangle has complex dimension at most one -/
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

variable {ν : ℝ}

def HighLine (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ)
    (P Q : Matrix n n ℂ) : Prop :=
  ∀ (μ ν : ℝ) (V W : Matrix n n ℂ), P*V=V → V*Q=V → V ≠ 0 →
    F V=μ • V → 1-ρ ≤ μ → P*W=W → W*Q=W → W ≠ 0 →
    F W=ν • W → 1-ρ ≤ ν → ∃ c : ℂ, W=c • V

theorem normalize_orthogonal (hV : P*V=V) (hV' : V*Q=V) (hv : V ≠ 0)
    (he : F V=μ • V) (hW : P*W=W) (hW' : W*Q=W) (hw : W ≠ 0)
    (he' : F W=ν • W) (h0 : (Vᴴ*W).trace=0) (hQ : 0 ≤ Q.trace.re) :
    ∃ V' W' : Matrix n n ℂ, P*V'=V' ∧ V'*Q=V' ∧ ‖V'‖^2=Q.trace.re ∧
      F V'=μ • V' ∧ P*W'=W' ∧ W'*Q=W' ∧ ‖W'‖^2=Q.trace.re ∧
      F W'=ν • W' ∧ (V'ᴴ*W').trace=0 := by
  let c (A : Matrix n n ℂ) := Real.sqrt Q.trace.re / ‖A‖
  have ht {A : Matrix n n ℂ} (ha : A ≠ 0) : ‖c A • A‖^2=Q.trace.re := by
    rw [norm_smul,Real.norm_of_nonneg (by unfold c;positivity : 0 ≤ c A)]
    unfold c
    rw [div_mul_cancel₀ _ (norm_pos_iff.mpr ha).ne',Real.sq_sqrt hQ]
  have hf {A : Matrix n n ℂ} {r : ℝ} (ha : F A=r • A) : F (c A • A)=r • (c A • A) := by
    rw [← Complex.coe_smul,map_smul,ha,smul_comm]
  refine ⟨c V • V,c W • W,by rw [Matrix.mul_smul,hV],by rw [Matrix.smul_mul,hV'],
    ht hv,hf he,by rw [Matrix.mul_smul,hW],by rw [Matrix.smul_mul,hW'],ht hw,hf he',?_⟩
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    h0,smul_zero,smul_zero]

theorem high_line_of_test (hf : Channel F)
    (ht : ∀ (μ ν : ℝ) (V W : Matrix n n ℂ), P*V=V → V*Q=V → V ≠ 0 →
      F V=μ • V → 1-ρ ≤ μ → P*W=W → W*Q=W → W ≠ 0 →
      F W=ν • W → 1-ρ ≤ ν → (Vᴴ*W).trace ≠ 0) :
    HighLine F ρ P Q := by
  intro μ ν V W hV hV' hv he hm hW hW' hw he' hm'
  have h0 := ht μ ν V W hV hV' hv he hm hW hW' hw he' hm'
  have hμ : μ=ν := by
    have h := hf.adjoint V W
    rw [he,he',conjTranspose_smul,star_trivial,Matrix.mul_smul,Matrix.smul_mul,
      trace_smul,trace_smul,← Complex.coe_smul,← Complex.coe_smul,smul_eq_mul,smul_eq_mul] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ h0 h.symm)
  subst ν
  let c := (Vᴴ*W).trace/(Vᴴ*V).trace
  refine ⟨c,?_⟩
  by_contra h
  have h1 : (Vᴴ*V).trace ≠ 0 := by
    intro hz
    have hh := HS.sq_trace V
    rw [hz,Complex.zero_re] at hh
    exact (pow_pos (norm_pos_iff.mpr hv) 2).ne' hh
  have hh := ht μ μ V (W-c • V) hV hV' hv he hm
    (by rw [Matrix.mul_sub,hW,Matrix.mul_smul,hV])
    (by rw [Matrix.sub_mul,hW',Matrix.smul_mul,hV']) (sub_ne_zero.mpr h)
    (by rw [map_sub,map_smul,he,he',smul_sub,smul_comm c μ]) hm
  apply hh
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ h1).symm

theorem walk_high_line (v : J → unitaryGroup n ℂ) (b : ℕ)
    (hp : Projection P) (hq : Projection Q) (hne : 0 < Q.trace.re)
    (hle : P.trace.re ≤ Q.trace.re) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/1024)
    (hd : ∀ A, Q*A=A → A*Q=A →
      ‖(lazyMatrix v ^ b) A - (A.trace / Q.trace) • Q‖ ≤ ρ^4 * ‖A‖)
    (hc : PolarControl (lazyMatrix v ^ b) ρ P Q) :
    HighLine (lazyMatrix v ^ b) ρ P Q := by
  apply high_line_of_test (power_channel _ _)
  intro μ ν V W hV hV' hv he hm hW hW' hw he' hm' h0
  obtain ⟨V',W',h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    normalize_orthogonal hV hV' hv he hW hW' hw he' h0 hne.le
  exact high_nonorthogonal v b hp hq hne hle hρ hρ' hd hc
    h1 h2 h3 h4 hm h5 h6 h7 h8 hm' h9

end LinearTest.Internal.Improvement
