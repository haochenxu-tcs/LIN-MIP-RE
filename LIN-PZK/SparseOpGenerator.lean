import SparseOpGap
import LinearTest.CorrectionLimits

/-!
# Recovering a representation from generator products

Proof of (135) and the first half of Lemma 6.5, reusing the polar
decomposition and spectral cutoff from the full-table correction.
The errors here are unnormalized squared Frobenius norms.
-/
noncomputable section
namespace PZK.SparseOp

open LinearTest LinearTest.Correction Finset Matrix
open scoped Matrix BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {F n m I : Type} [Group F] [Fintype F] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype I]

def defect (U : F → unitaryGroup n ℂ) (g : F) :=
  𝔼 t, ‖(U (g*t)).val - (U g).val * (U t).val‖^2

/-- The reference regular representation moves coordinates on the right.
Indexing by the inverse and taking the adjoint converts its intertwining
error to the test with a generator on the left. -/
theorem left_dilation (U : F → unitaryGroup n ℂ) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
      (π : F →* unitaryGroup m ℂ) (V : Matrix m n ℂ),
      Vᴴ * V = 1 ∧ ∀ g, ‖(π g).val * V - V * (U g).val‖^2 = defect U g := by
  classical
  let W := fun t => (U t⁻¹)⁻¹
  let V := column W
  let π : F →* unitaryGroup (F × n) ℂ := regular n
  refine ⟨F × n, inferInstance, inferInstance, π, V, column_isometry W, ?_⟩
  intro g
  have hi : (π g⁻¹).val * (π g).val = 1 := by
    rw [map_inv]; exact (π g).property.1
  have hu : (U g).val * (W g⁻¹).val = 1 := by
    simp only [W,inv_inv]
    exact (U g).property.2
  calc
    _ = ‖(π g⁻¹).val * V - V * (W g⁻¹).val‖^2 := by
      rw [← HS.left (π g⁻¹) ((π g).val * V - V * (U g).val),
        ← HS.right (W g⁻¹),Matrix.mul_sub,← Matrix.mul_assoc,hi,Matrix.one_mul,
        Matrix.sub_mul,Matrix.mul_assoc _ _ (W g⁻¹).val,Matrix.mul_assoc,hu,Matrix.mul_one,
        norm_sub_rev]
    _ = _ := by
      rw [show π = regular n from rfl, show V = column W from rfl,regular_defect,defect]
      refine Fintype.expect_equiv (Equiv.inv F) _ _ ?_
      intro k
      simp only [W,_root_.mul_inv_rev,inv_inv,Equiv.inv_apply]
      rw [← frobenius_norm_conjTranspose ((U (g*k⁻¹)).val - (U g).val * (U k⁻¹).val),
        conjTranspose_sub,conjTranspose_mul]
      rfl

omit [DecidableEq m] in
private theorem mul_iso (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (A : Matrix n m ℂ) :
    ‖V * A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),HS.sq_trace,HS.sq_trace,
    conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hV,Matrix.one_mul]

private theorem commute_range (R : unitaryGroup m ℂ) (U : unitaryGroup n ℂ)
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    ‖R.val * (V * Vᴴ) - (V * Vᴴ) * R.val‖^2 ≤ 4 * ‖R.val * V - V * U.val‖^2 := by
  let D := R.val * V - V * U.val
  have hR : R.valᴴ * R.val = 1 := R.property.1
  have hU : U.val * U.valᴴ = 1 := U.property.2
  have he : U.val * Dᴴ * R.val = U.val * Vᴴ - Vᴴ * R.val := by
    unfold D
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,Matrix.mul_sub,
      ← Matrix.mul_assoc U.val U.valᴴ,hU,Matrix.one_mul,Matrix.sub_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,hR,Matrix.mul_one]
  have he' : R.val * (V * Vᴴ) - (V * Vᴴ) * R.val =
      D * Vᴴ + V * (U.val * Dᴴ * R.val) := by
    rw [he]
    unfold D
    rw [Matrix.sub_mul,Matrix.mul_sub]
    simp only [Matrix.mul_assoc,sub_add_sub_cancel]
  have hx : ‖D * Vᴴ‖ = ‖D‖ := by
    rw [← frobenius_norm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      mul_iso V hV,frobenius_norm_conjTranspose]
  have hb := norm_add_le (D * Vᴴ) (V * (U.val * Dᴴ * R.val))
  rw [hx,mul_iso V hV,HS.right,HS.left,frobenius_norm_conjTranspose,← two_mul] at hb
  rw [he']
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
  rw [mul_pow]; norm_num; rfl

set_option maxHeartbeats 480000 in
theorem Gap.average {S : I → F} {K : ℝ} (gap : Gap S K)
    (π : F →* unitaryGroup m ℂ) (P : Matrix m m ℂ) (hP : P.IsHermitian) :
    ∃ Q : Matrix m m ℂ, Q.IsHermitian ∧ (∀ h : F, (π h).val * Q = Q * (π h).val) ∧
      ‖Q - P‖^2 ≤ K * ∑ i, ‖(π (S i)).val * P - P * (π (S i)).val‖^2 := by
  let A := fun h => (π h).val * P * (π h).valᴴ
  let M := K * ∑ i, ‖(π (S i)).val * P - P * (π (S i)).val‖^2
  refine ⟨𝔼 h, A h, ?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    simp only [expect,A,conjTranspose_smul,star_trivial,conjTranspose_sum,
      conjTranspose_mul,conjTranspose_conjTranspose,hP.eq,Matrix.mul_assoc]
  · intro h
    rw [mul_expect,expect_mul]
    apply Fintype.expect_equiv (Equiv.mulLeft h)
    intro g
    have hu : (π h).valᴴ * (π h).val = 1 := (π h).property.1
    change (π h).val * A g = A (h*g) * (π h).val
    unfold A
    rw [map_mul]
    change _ = ((π h).val * (π g).val * P * ((π h).val * (π g).val)ᴴ) * (π h).val
    simp only [conjTranspose_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  · have hM : 0 ≤ M := (sq_nonneg _).trans (gap.adjoint π P 1)
    have he : (𝔼 h, A h) - P = 𝔼 h, (A h - P) := by
      rw [expect_sub_distrib,Fintype.expect_const]
    rw [he]
    apply (Real.le_sqrt (norm_nonneg _) hM).mp
    have norm_mean : ‖𝔼 h, (A h - P)‖ ≤ 𝔼 h, ‖A h - P‖ := by
      apply Finset.le_expect_of_subadditive norm_zero norm_add_le
      intro j a
      have cast (z : ℚ≥0) : ‖z • a‖ = z • ‖a‖ := by
        simpa [NNRat.cast_smul_eq_nnqsmul] using norm_smul (z : ℝ) a
      exact cast _
    refine norm_mean.trans ?_
    rw [← Fintype.expect_const (ι := F) (Real.sqrt M)]
    refine expect_le_expect fun h _ => (Real.le_sqrt (norm_nonneg _) hM).mpr ?_
    have hu : (π h).valᴴ * (π h).val = 1 := (π h).property.1
    rw [← HS.right (π h) (A h - P),Matrix.sub_mul]
    unfold A
    rw [Matrix.mul_assoc _ (π h).valᴴ,hu,Matrix.mul_one]
    exact gap.adjoint π P h


/-- Generator-only correction. The common embedding is chosen here,
before inspecting any of the address lists. -/
theorem correct_generators (U : F → unitaryGroup n ℂ) (S : I → F)
    {K : ℝ} (k0 : 0 ≤ K) (gap : Gap S K) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (ρ : F →* unitaryGroup d ℂ)
      (T : Matrix d n ℂ) (hT : Tᴴ * T = 1),
      Fintype.card n ≤ Fintype.card d ∧
      (Fintype.card d : ℝ) - Fintype.card n ≤ 16 * K * ∑ i, defect U (S i) ∧
      ∀ i, ‖(ρ (S i)).val - (pad T hT (U (S i))).val‖^2 ≤
        (384 * K + 4) * ∑ j, defect U (S j) := by
  obtain ⟨m,fm,dm,π,V,hV,hr⟩ := left_dilation U
  have hh : (V * Vᴴ).IsHermitian := by rw [Matrix.IsHermitian,conjTranspose_mul,
    conjTranspose_conjTranspose]
  obtain ⟨Q,hQ,hi,hq⟩ := gap.average π _ hh
  obtain ⟨s,fs,ds,W,hW,hc,hw⟩ := spectral_cut hV hQ
  obtain ⟨d,fd,dd,ρ,T,hT,hl,hu,ht⟩ := compress U π V hV W hW (fun g => hc _ (hi g))
  have h₁ : ‖Q - V * Vᴴ‖^2 ≤ K * (4 * ∑ j, defect U (S j)) := by
    refine hq.trans (mul_le_mul_of_nonneg_left ?_ k0)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← hr]
    exact commute_range _ _ V hV
  refine ⟨d,fd,dd,ρ,T,hT,hl,by linarith only [hu,hw,h₁],fun i => ?_⟩
  have h₂ := ht (S i)
  rw [hr] at h₂
  have h₃ : defect U (S i) ≤ ∑ j, defect U (S j) :=
    single_le_sum (f := fun j => defect U (S j))
      (fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  linarith only [h₁,hw,h₂,h₃]

end PZK.SparseOp
