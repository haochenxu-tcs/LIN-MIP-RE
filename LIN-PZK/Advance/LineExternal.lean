import Advance.LineAmbient
import Advance.LineSign
import Advance.LineHalo

/-! # Uniform diagonal sign conjugation including the unmatched part -/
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

theorem sign_bound [DecidableEq Z] {M : Matrix Z Z ℂ} (hs : Mᴴ = M) (hu : M*M = 1) :
    OpBound M 1 := by
  have h : M ∈ unitaryGroup Z ℂ := by
    change Mᴴ * M = 1 ∧ M * Mᴴ = 1
    rw [hs]
    exact ⟨hu,hu⟩
  exact unitary_bound ⟨M,h⟩

variable {A B : I → Type} [∀ i, Group (A i)] [∀ i, Fintype (A i)]
    [∀ i, Group (B i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (X i)] [DecidableEq Z]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]

theorem uniform_sign (hf : Halo.Separate f)
    (U : Perm Z) (P : ∀ i, Free (A i) (X i)) (Q : ∀ i, Free (B i) (Y i))
    (θ : ∀ i, A i ≃* B i) (δ : I → ℝ)
    (hp : ∀ i a, metric (e i) (f i) U ((P i).perm a) ((Q i).perm (θ i a)) ≤ δ i)
    (M : Matrix Z Z ℂ) (c : ∀ i, A i → ℂ) (hs : Mᴴ = M) (hu : M*M = 1)
    (hr : ∀ i, (pointColumns (e i))ᴴ * M =
      shiftCombination (P i).act (c i) * (pointColumns (e i))ᴴ) :
    let N := completeAmbient f (fun i => shiftCombination (Q i).act (c i ∘ (θ i).symm))
    Nᴴ = N ∧ N*N = 1 ∧
    ‖pointColumns U * M * (pointColumns U)ᴴ - N‖^2 ≤
      4 * ((Fintype.card Z : ℝ) - (∑ i, (Fintype.card (X i) : ℝ)) +
        3 * ∑ i, δ i * Fintype.card (X i)) := by
  let D := fun i => shiftCombination (Q i).act (c i ∘ (θ i).symm)
  intro N
  have hD : ∀ i, (D i)ᴴ = D i ∧ D i * D i = 1 := by
    intro i
    have h := restricted_sign (e i) hs hu (hr i)
    exact carried_sign (P i) (Q i) (θ i) h.1 h.2
  have hN : Nᴴ = N ∧ N*N = 1 := complete_sign hf D hD
  choose W hw hw' _ using fun i =>
    uniform_matched (e i) (f i) U (P i) (Q i) (θ i) (hp i)
  have hlo := ambient_cost hf e U W δ hw (fun i =>
    matched_mass_lower (e i) (f i) U _ _ (hp i 1))
  have heq : ambientBlocks e f W * M = N * ambientBlocks e f W :=
    exact_by_columns hr (complete_left hf D) (fun i => hw' i (c i))
  refine ⟨hN.1,hN.2,?_⟩
  rw [conjugate_error]
  have hb := block_interchange (V:=pointColumns U) (sign_bound hs hu)
    (sign_bound hN.1 hN.2) heq
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  rw [mul_pow]
  linarith only [hlo]

end LinearTest.Path
