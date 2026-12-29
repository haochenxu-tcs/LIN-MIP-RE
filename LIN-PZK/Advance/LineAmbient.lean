import Advance.LineTrack
import Advance.LineUniform

/-! # Uniform ambient conjugation estimate for the matched group algebras

The complement of the source blocks is uncontrolled. The output is zero
outside the matched target blocks. Both families may miss points. -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

variable {I Z : Type} [Fintype I] [Fintype Z]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z} {f : ∀ i, Y i ↪ Z}

theorem conjugate_error (U : Perm Z) (M N : Matrix Z Z ℂ) :
    ‖pointColumns U * M * (pointColumns U)ᴴ - N‖ =
      ‖pointColumns U * M - N * pointColumns U‖ := by
  let v : unitaryGroup Z ℂ := ⟨pointColumns U, pointColumns_unitary _⟩
  rw [← HS.right v (pointColumns U * M * (pointColumns U)ᴴ - N)]
  change ‖_ * pointColumns U‖ = _
  rw [Matrix.sub_mul,Matrix.mul_assoc,pointColumns_isometry U.injective,Matrix.mul_one]

variable {A B : I → Type} [∀ i, Group (A i)] [∀ i, Fintype (A i)]
    [∀ i, Group (B i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (X i)]

theorem uniform_ambient (he : Halo.Separate e) (hf : Halo.Separate f)
    (U : Perm Z) (P : ∀ i, Free (A i) (X i)) (Q : ∀ i, Free (B i) (Y i))
    (θ : ∀ i, A i ≃* B i) (δ : I → ℝ)
    (hp : ∀ i a, metric (e i) (f i) U ((P i).perm a) ((Q i).perm (θ i a)) ≤ δ i) :
    let L := (Fintype.card Z : ℝ) - (∑ i, (Fintype.card (X i) : ℝ)) +
      3 * ∑ i, δ i * Fintype.card (X i)
    ∃ W : Matrix Z Z ℂ, ‖W - pointColumns U‖^2 ≤ L ∧
      ∀ (M : Matrix Z Z ℂ) (c : ∀ i, A i → ℂ), OpBound M 1 →
        (∀ i, (pointColumns (e i))ᴴ * M =
          shiftCombination (P i).act (c i) * (pointColumns (e i))ᴴ) →
        let N := ambientBlocks f f (fun i => shiftCombination (Q i).act (c i ∘ (θ i).symm))
        OpBound N 1 ∧ W*M = N*W ∧ ‖pointColumns U * M * (pointColumns U)ᴴ - N‖^2 ≤ 4*L := by
  intro L
  choose W hw hw' hball using fun i =>
    uniform_matched (e i) (f i) U (P i) (Q i) (θ i) (hp i)
  have hlo : ‖ambientBlocks e f W - pointColumns U‖^2 ≤ L :=
    ambient_cost hf e U W δ hw (fun i =>
      matched_mass_lower (e i) (f i) U _ _ (hp i 1))
  refine ⟨ambientBlocks e f W,hlo,?_⟩
  intro M c hm hr N
  have hN : OpBound N 1 := ambient_contraction hf _ (fun i =>
    (hball i (c i) (restricted_opBound (e i) hm (hr i))).1)
  have heq : ambientBlocks e f W * M = N * ambientBlocks e f W :=
    ambient_exact hf hr (fun i => hw' i (c i))
  refine ⟨hN,heq,?_⟩
  rw [conjugate_error]
  refine (pow_le_pow_left₀ (norm_nonneg _) (block_interchange hm hN heq (V:=pointColumns U)) 2).trans ?_
  rw [mul_pow]
  linarith only [hlo]

end LinearTest.Path
