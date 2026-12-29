import LinearTest.CompressCorrection
import LinearTest.CorrectionAverage
import LinearTest.RegularDilation
import LinearTest.SpectralCut

/-!
# Correction of the external representation (P Lemma G.1)

The raw Frobenius estimate precedes normalization. The same isometry
and genuine representation serve all distributions on the first factor.
The normalization in the conclusion is by the new dimension, and the
multiplicative defect is normalized by the original dimension.
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Finset
open scoped Matrix BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {F n : Type} [Group F] [Fintype F] [Fintype n] [DecidableEq n]

/-- Squared Frobenius estimates before dividing by the dimension. -/
theorem correct_raw (U : F → unitaryGroup n ℂ) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (ρ : F →* unitaryGroup d ℂ)
      (T : Matrix d n ℂ) (hT : Tᴴ * T = 1),
      Fintype.card n ≤ Fintype.card d ∧
      (Fintype.card d : ℝ) - Fintype.card n ≤
        16 * (𝔼 h, 𝔼 k, ‖(U (h*k)).val - (U h).val * (U k).val‖^2) ∧
      (𝔼 h, ‖(ρ h).val - (pad T hT (U h)).val‖^2) ≤
        388 * (𝔼 h, 𝔼 k, ‖(U (h*k)).val - (U h).val * (U k).val‖^2) := by
  obtain ⟨m, fm, dm, π, V, hV, hr⟩ := regular_dilation U
  obtain ⟨Q, hQ, hi, hq⟩ := average U π V hV
  obtain ⟨s, fs, ds, W, hW, hc, hw⟩ := spectral_cut hV hQ
  obtain ⟨d, fd, dd, ρ, T, hT, hl, hu, ht⟩ :=
    compress U π V hV W hW (fun g => hc _ (hi g))
  refine ⟨d, fd, dd, ρ, T, hT, hl, ?_, ?_⟩
  · linarith only [hu, hr, hq, hw]
  · have he := expect_le_expect (s := univ) (fun h _ => ht h)
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at he
    linarith only [he, hr, hq, hw]

/-- P Lemma G.1. There is one extension by identity and one exact
representation for all probability laws, with absolute constants.
In dimension zero all normalized quantities use Lean's zero division. -/
theorem correct (U : F → unitaryGroup n ℂ) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (ρ : F →* unitaryGroup d ℂ)
      (T : Matrix d n ℂ) (hT : Tᴴ * T = 1),
      Fintype.card n ≤ Fintype.card d ∧
      (Fintype.card d : ℝ) ≤ Fintype.card n + 16 * Fintype.card n * eta U ∧
      ∀ ν : F → ℝ, (∀ h, 0 ≤ ν h) → (∑ h, ν h) = 1 →
        (∑ h, ν h * HS.dist₂ (ρ h) (pad T hT (U h)) ^ 2) ≤
          6144 * eta U + 3 * etaLaw U ν := by
  cases isEmpty_or_nonempty n with
  | inl hn =>
    have hT : (1 : Matrix n n ℂ)ᴴ * 1 = 1 := by simp
    refine ⟨n, inferInstance, inferInstance, 1, 1, hT, le_rfl, ?_, ?_⟩
    · simp
    · intro ν _ _
      simp [HS.dist₂, eta, etaLaw]
  | inr hn =>
    obtain ⟨d, fd, dd, ρ, T, hT, hl, hu, he⟩ := correct_raw U
    refine ⟨d, fd, dd, ρ, T, hT, hl, ?_, ?_⟩
    · have hp : (Fintype.card n : ℝ) ≠ 0 := by positivity
      rw [eta, mul_assoc, mul_div_cancel₀ _ hp]
      linarith only [hu]
    · apply weighted U ρ T hT hl
      exact he.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))

end LinearTest.Correction
