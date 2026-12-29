import Advance.ControlGround
import Advance.ControlCertified
import Advance.ControlModels

/-! The finite list required by weighted ground recovery consists of
actual chart relations. It may be indexed by the entire type palette,
independently of the type of keys in the sampler. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Matrix Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O I : Type} [Fintype J] [Fintype I]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (V : I → Shape r) (hi : Center.groundList V ⊆ P.chart)
    (w : ExternalPorts.Law (ground r)) (hw : w ∈ Center.groundTests V)

include hs hi hw

theorem ground_returns_full :
    Tower.Returns l (onControls σ P C B S) (rename Sum.inl w.val) := by
  rw [Tower.returns_iff,Recovery.eval_word]
  exact chart_valid σ P C B ℓ hs (Center.liftLaw w) (hi (Finset.mem_image_of_mem _ hw))

theorem ground_returns :
    Tower.Returns l (fun i g => onControls σ P C B S i (.inl g)) w.val := by
  have h := ground_returns_full σ P C B ℓ hs V hi w hw
  simp only [Tower.Returns,rename_eval] at h
  exact h

end LinearTest.Hon.Generate
