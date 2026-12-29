import Advance.BlockDiscard
import Advance.BlockMiddle

/-! # Rectangular spectral dichotomy in ALT (5.5)

A nonzero eigenvector can be rescaled to the larger trace. Both
orientations of a retained pair are controlled. A loop may also be tested.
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

theorem normalize_mode (hl : P*V=V) (hr : V*Q=V) (hne : V ≠ 0)
    (he : F V=μ • V) (M : ℝ) (hM : 0 ≤ M) :
    ∃ X : Matrix n n ℂ, P*X=X ∧ X*Q=X ∧ F X=μ • X ∧ ‖X‖^2=M := by
  let c := Real.sqrt M / ‖V‖
  refine ⟨c • V,by rw [Matrix.mul_smul,hl],by rw [Matrix.smul_mul,hr],?_,?_⟩
  · rw [← Complex.coe_smul,map_smul,he,Complex.coe_smul,smul_comm,Complex.coe_smul]
  · rw [norm_smul,Real.norm_of_nonneg (by unfold c;positivity : 0 ≤ c)]
    unfold c
    rw [div_mul_cancel₀ _ (norm_pos_iff.mpr hne).ne',Real.sq_sqrt hM]

theorem mode_le_one (hf : Channel F) (he : F V=μ • V) (hne : V ≠ 0)
    (hs : (F (Vᴴ*V) - (F V)ᴴ*F V).PosSemidef) : μ ≤ 1 := by
  have ht := tr_pos hs
  rw [trace_sub,Complex.sub_re,hf.trace,← HS.sq_trace,← HS.sq_trace,he,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs] at ht
  have hh : μ^2 ≤ 1 :=
    (mul_le_mul_iff_of_pos_right (pow_pos (norm_pos_iff.mpr hne) 2)).mp
      (by linarith only [ht])
  nlinarith only [hh]

theorem small_or_high (hp : Projection P) (hq : Projection Q)
    (hle : P.trace.re ≤ Q.trace.re) (hq' : Q ≠ 0)
    (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ*A) - (F A)ᴴ*F A).PosSemidef)
    (hd : ∀ X, Q*X=X → X*Q=X →
      ‖F X - (X.trace / Q.trace) • Q‖ ≤ σ * ‖X‖)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hσ : σ ≤ ρ^4)
    (ht : ¬testEdge F ρ P Q)
    (hl : P*V=V) (hr : V*Q=V) (hne : V ≠ 0) (he : F V=μ • V) :
    |μ| ≤ ρ ∨ 1-ρ ≤ μ ∧ μ ≤ 1 := by
  by_cases hm : |μ| ≤ ρ
  · exact Or.inl hm
  refine Or.inr ⟨?_,mode_le_one hf he hne (hs _)⟩
  by_contra! hh
  have hQ := zero_lt_one.trans_le (hq.tr_ge_one hq')
  obtain ⟨X,hL,hR,hE,hN⟩ := normalize_mode hl hr hne he _ hQ.le
  have h1 := moment_bound hq hR hN hQ (hs X) hE hd
  exact ht ⟨hle,intermediate_test hp hq hle hL hR hN hQ hf hE h1 hρ hρ'
    hσ (lt_of_not_ge hm) (by linarith only [hh])⟩

omit [Fintype I] in
theorem spectral_strip {E : I → Matrix n n ℂ} {t : Finset I}
    (hp : ∀ i, Projection (E i)) (hn : ∀ i, E i ≠ 0)
    (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ*A) - (F A)ᴴ*F A).PosSemidef)
    (hd : ∀ i X, E i*X=X → X*E i=X →
      ‖F X - (X.trace / (E i).trace) • E i‖ ≤ σ * ‖X‖)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hσ : σ ≤ ρ^4)
    (ht : ∀ i ∈ t, ∀ j ∈ t, ¬testEdge F ρ (E i) (E j))
    {i j : I} (hi : i ∈ t) (hj : j ∈ t)
    (hl : E i*V=V) (hr : V*E j=V) (hne : V ≠ 0) (he : F V=μ • V) :
    |μ| ≤ ρ ∨ 1-ρ ≤ μ ∧ μ ≤ 1 := by
  rcases le_total (E i).trace.re (E j).trace.re with h|h
  · exact small_or_high (hp i) (hp j) h (hn j) hf hs (hd j) hρ hρ' hσ
      (ht i hi j hj) hl hr hne he
  · apply small_or_high (V:=Vᴴ) (hp j) (hp i) h (hn i) hf hs (hd i) hρ hρ' hσ
      (ht j hj i hi)
    · simpa only [conjTranspose_mul,(hp j).herm] using congrArg conjTranspose hr
    · simpa only [conjTranspose_mul,(hp i).herm] using congrArg conjTranspose hl
    · intro hz
      exact hne (by simpa using congrArg conjTranspose hz)
    · rw [hf.map_star,he,conjTranspose_smul,star_trivial]

end LinearTest.Internal.Improvement
