import Advance.LineSpectrum
import Advance.LineAdjust

/-! # From the spectral strip to a norm estimate on every retained rectangle -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}


def Strip (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ) (P Q : Matrix n n ℂ) : Prop :=
  ∀ (a : ℝ) (Y : Matrix n n ℂ), P*Y=Y → Y*Q=Y → Y ≠ 0 → F Y=a • Y →
    |a| ≤ ρ ∨ 1-ρ ≤ a ∧ a ≤ 1

theorem unrelated_small (hf : Channel F) (hp : Projection P)
    (hb : ∀ A, F (P*A*Q)=P*F A*Q) (hρ : 0 ≤ ρ)
    (hs : Strip F ρ P Q) (ht : ¬HighPair F ρ P Q)
    (A : Matrix n n ℂ) (hl : P*A=A) (hr : A*Q=A) :
    ‖F A‖ ≤ ρ * ‖A‖ := by
  refine restricted_small (V:=0) (μ:=0) hf hb hp (by simp) hρ ?_ hl hr (by simp)
  intro Y a h1 h2 _ hn he
  rcases hs a Y h1 h2 hn he with h|h
  · exact h
  · exact False.elim (ht ⟨Y,a,h1,h2,hn,he,h.1⟩)

theorem high_orthogonal_small (hf : Channel F) (hp : Projection P)
    (hb : ∀ A, F (P*A*Q)=P*F A*Q) (hρ : 0 ≤ ρ)
    (hs : Strip F ρ P Q) (ht : HighLine F ρ P Q)
    (hV : P*V=V) (hV' : V*Q=V) (hv : V ≠ 0) (he : F V=μ • V) (hm : 1-ρ ≤ μ)
    (A : Matrix n n ℂ) (hl : P*A=A) (hr : A*Q=A) (ho : (Vᴴ*A).trace=0) :
    ‖F A‖ ≤ ρ * ‖A‖ := by
  refine restricted_small hf hb hp he hρ ?_ hl hr ho
  intro Y a h1 h2 h3 hn hY
  rcases hs a Y h1 h2 hn hY with h|h
  · exact h
  · obtain ⟨c,hc⟩ := ht μ a V Y hV hV' hv he hm h1 h2 hn hY h.1
    rw [hc,Matrix.mul_smul,trace_smul,smul_eq_mul] at h3
    have hc0 := (mul_eq_zero.mp h3).resolve_right (gram_trace_ne hv)
    exact False.elim (hn (by rw [hc,hc0,zero_smul]))

theorem high_line_norm (hf : Channel F) (hp : Projection P)
    (hb : ∀ A, F (P*A*Q)=P*F A*Q) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hs : Strip F ρ P Q) (ht : HighLine F ρ P Q)
    (hV : P*V=V) (hV' : V*Q=V) (hv : V ≠ 0) (he : F V=μ • V) (hm : 1-ρ ≤ μ)
    (A : Matrix n n ℂ) (hl : P*A=A) (hr : A*Q=A) :
    ‖F A - lineProjection V A‖ ≤ 2*ρ*‖A‖ := by
  have hu : μ ≤ 1 := by
    rcases hs μ V hV hV' hv he with h|h
    · exact (le_abs_self _).trans (h.trans hρ')
    · exact h.2
  let B := lineProjection V A
  have hB : F B=μ • B := by
    unfold B lineProjection
    rw [map_smul,he,smul_comm]
  have hD : ‖F B-B‖ ≤ ρ * ‖A‖ := by
    have hh : μ • B - B = (μ-1) • B := by rw [sub_smul,one_smul]
    rw [hB,hh,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu)]
    exact mul_le_mul (by linarith only [hm]) (line_le V A) (norm_nonneg _) hρ
  obtain ⟨h1,h2⟩ := residual_corner hV hV' hl hr
  have hc := (high_orthogonal_small hf hp hb hρ hs ht hV hV' hv he hm
    _ h1 h2 (line_residual _ _)).trans (mul_le_mul_of_nonneg_left (residual_le V A) hρ)
  rw [map_sub] at hc
  have h := norm_sub_le_norm_sub_add_norm_sub (F A) (F B) B
  change ‖F A-F B‖ ≤ _ at hc
  change ‖F A-B‖ ≤ _
  linarith only [h,hc,hD]

end LinearTest.Internal.Improvement
