import LinearTest.HilbertSchmidt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Invariant average of the range projection (P Lemma G.1)

The estimates use unnormalized rectangular Frobenius norms.
-/
noncomputable section
namespace LinearTest.Correction
open Matrix Finset
open scoped Matrix BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {F n m : Type} [Fintype F] [Group F] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
private theorem iso_left {A : Matrix m n ℂ} (h : Aᴴ * A = 1) (B : Matrix n m ℂ) :
    ‖A * B‖ = ‖B‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), HS.sq_trace, HS.sq_trace,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, h, Matrix.one_mul]

omit [DecidableEq m] in
private theorem projection_dist {A B : Matrix m n ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ‖A * Aᴴ - B * Bᴴ‖^2 ≤ 4 * ‖A - B‖^2 := by
  have ha : ‖(A-B)*Aᴴ‖ = ‖A-B‖ := by
    rw [← frobenius_norm_conjTranspose ((A-B)*Aᴴ),conjTranspose_mul,
      conjTranspose_conjTranspose,iso_left hA,frobenius_norm_conjTranspose]
  have hb : ‖B*(A-B)ᴴ‖ = ‖A-B‖ := by
    rw [iso_left hB,frobenius_norm_conjTranspose]
  have ht := norm_add_le ((A-B)*Aᴴ) (B*(A-B)ᴴ)
  rw [ha,hb,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel] at ht
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  convert hs using 1
  ring

omit [DecidableEq m] in
private theorem mean_sq (A : F → Matrix m m ℂ) :
    ‖𝔼 i, A i‖^2 ≤ 𝔼 i, ‖A i‖^2 := by
  have ht : ‖𝔼 i, A i‖ ≤ 𝔼 i, ‖A i‖ := by
    apply Finset.le_expect_of_subadditive norm_zero norm_add_le
    intro n a
    have hi (q : ℚ≥0) : ‖q • a‖ = q • ‖a‖ := by
      simpa [NNRat.cast_smul_eq_nnqsmul] using norm_smul (q : ℝ) a
    exact hi _
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  let r := 𝔼 i, ‖A i‖
  have h : 0 ≤ 𝔼 i, (r - ‖A i‖)^2 := expect_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← mul_expect] at h
  unfold r at h
  linarith only [h]

set_option maxHeartbeats 450000 in
theorem average (U : F → Matrix.unitaryGroup n ℂ) (π : F →* Matrix.unitaryGroup m ℂ)
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    ∃ Q : Matrix m m ℂ, Q.IsHermitian ∧ (∀ h : F, (π h).val * Q = Q * (π h).val) ∧
      ‖Q - V * Vᴴ‖^2 ≤ 4 * (𝔼 h, ‖(π h).val * V - V * (U h).val‖^2) := by
  let A := fun h => (π h).val * V
  let P := fun h => A h * (A h)ᴴ
  refine ⟨𝔼 h, P h, ?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    simp only [expect,conjTranspose_smul,star_trivial,conjTranspose_sum,P,
      conjTranspose_mul,conjTranspose_conjTranspose]
  · intro h
    rw [mul_expect,expect_mul]
    apply Fintype.expect_equiv (Equiv.mulLeft h)
    intro g
    have he : A (h*g) = (π h).val * A g := by
      unfold A
      rw [map_mul,← Matrix.mul_assoc]
      rfl
    have hu : (π h).valᴴ * (π h).val = 1 := (π h).property.1
    change _ = P (h*g) * _
    simp only [P,he,conjTranspose_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  · have he : (𝔼 h, P h) - V * Vᴴ = 𝔼 h, (P h - V * Vᴴ) := by
      rw [expect_sub_distrib,Fintype.expect_const]
    rw [he,mul_expect]
    refine (mean_sq (fun h => P h - V * Vᴴ)).trans (expect_le_expect ?_)
    intro h _
    have hu : (π h).valᴴ * (π h).val = 1 := (π h).property.1
    have hv : (U h).valᴴ * (U h).val = 1 := (U h).property.1
    have hw : (U h).val * (U h).valᴴ = 1 := (U h).property.2
    have ha : (A h)ᴴ * A h = 1 := by
      unfold A
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (π h).valᴴ,
        hu, Matrix.one_mul,hV]
    have hb : (V * (U h).val)ᴴ * (V * (U h).val) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,hV,Matrix.one_mul,hv]
    have hz : V * (U h).val * (V * (U h).val)ᴴ = V * Vᴴ := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U h).val,hw,Matrix.one_mul]
    rw [← hz]
    exact projection_dist ha hb

end LinearTest.Correction
