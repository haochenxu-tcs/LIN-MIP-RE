import Advance.ExpandPull
import Advance.OuterBits
import Advance.QuotTests

/-! # The actual bit permutations on any sequence of accurate components
are realized by central involution labels. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Hamming Atom
open Generate Draw Test Words BitGame Parity
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) {f : ℕ → ℕ}

def bitLift (r p : ℕ) [Fact p.Prime] (j : J) : PhiCover r p J :=
  PresentedGroup.mk (phiR r p J : Set (FreeGroup (Source r p J)))
    (FreeGroup.mk (bit_expression r p j).choose)

include hs hc in
theorem bitClose (j : J) :
    Close l (fun i => phiPerm σ P C B S i (bitLift r p j))
      (fun i => onBit σ P C B S i j) := by
  let w := (bit_expression r p j).choose
  apply Close.trans (b := fun i => word (orient (onRoots σ P C B S i)) w)
  · exact phiPerm_word σ P C B ℓ hs hc w
  · exact Close.symm (bit_word σ P C B ℓ hs j)

include hs hc hT in
theorem bitMarks (hh : 0 < h) (hf : Tendsto f atTop l) (A : ∀ n, (T.S (f n)).Cell) :
    ∃ (δ : ℕ → ℝ) (M : ∀ n, Marks J (Source r p J) (Cell T f A n)
        (onCell T f A n ∘ phiMark r p J) (δ n)),
      (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n => density {x : Cell T f A n |
        onBit σ P C B S (f n) j x.val ≠ ((M n).V ((M n).z j) x).val}) atTop (𝓝 0) := by
  letI : Countable (PhiCover r p J) := phiCountable r p J
  apply (hT.retains σ P C B).marks A hf (phiPerm_mul σ P C B ℓ hs hc)
    (phiT r p J) hh (phiMark_generates r p J) (bitLift r p) (onBit σ P C B S)
    (bitClose σ P C B ℓ hs hc) _ (bit_mul σ P C B ℓ hs)
  · intro j z
    have hz : Close l (fun i => phiPerm σ P C B S i (phiMark r p J z))
        (fun i => onRoots σ P C B S i z) := phiPerm_gen σ P C B ℓ hs hc z
    exact Centralizes.change (W := fun i => onRoots σ P C B S i z)
      (bit_comm σ P C B ℓ hs j z) hz.symm
  · intro j
    exact hT.eqn (.inl (bitLift r p j)) (.inr (.inr (.inr j))) (bitClose σ P C B ℓ hs hc j)

end LinearTest.Hon.FiniteImage
