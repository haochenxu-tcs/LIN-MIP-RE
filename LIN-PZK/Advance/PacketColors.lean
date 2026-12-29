import Advance.PacketBuild
import Recovery.HonReadout
/-! A control edge is costed using the actual old color, measured on all
original points. No edge or rank selection is made in this estimate. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J)
    (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)

def ColorStationary :=
  ∀ z : Controls r, Tendsto (fun i => density {x |
    field σ P C B S i (onControls σ P C B S i z x) ≠ field σ P C B S i x}) atTop (𝓝 0)

theorem colors {ℓ : ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R atTop S d)
    (hk : 1 ≤ k) (h2 : (2 : ZMod p) ≠ 0) : ColorStationary σ P C B S := by
  intro z
  apply Tendsto.congr' _ ((concrete k p σ P C).invariant B ℓ hs
    (concrete_color σ P C hk) h2 z)
  filter_upwards with i
  rw [colorLoss,eval_single]
  unfold density
  congr 2
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_points,Set.mem_setOf_eq]
  rfl

end LinearTest.Hon.FiniteImage
