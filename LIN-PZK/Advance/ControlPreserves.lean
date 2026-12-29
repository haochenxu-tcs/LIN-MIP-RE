import Advance.ControlStab

/-! Fixed words in the stabilizer transport the base bit to itself,
using only the tested guard limits. Each element of the honest
stabilizer is represented by such a path. No independence of the
choice of expression on the observed quotient is assumed. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Topology
attribute [local irreducible] System.time

theorem commutes_at_limit {I : Type} {X : ℕ → Type} [∀ i, Fintype (X i)]
    (l : Filter ℕ) (U : ∀ i, I → Perm (X i)) (a : ∀ i, Perm (X i)) (w : W I) :
    Near l (fun i => word (orient (U i)) w * a i)
      (fun i => a i * word (orient (U i)) w) ↔
      Commute (word (orient (OuterKit.read l U)) w) (OuterKit.project l a) := by
  rw [OuterKit.readWord,← OuterKit.project_iff]
  let y := fun i => word (orient (U i)) w
  change OuterKit.project l (y * a) = OuterKit.project l (a * y) ↔ _
  rw [map_mul,map_mul]
  rfl

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

include hs

theorem bitControl_word (j : J) (w : W (Ground r)) :
    Near l (fun i => word (orient (onControls σ P C B S i)) (guardPath (σ j) w) * onBit σ P C B S i j)
      (fun i => onBit σ P C B S i j * word (orient (onControls σ P C B S i)) (guardPath (σ j) w)) := by
  have h := commutes_at_limit (X:=fun i => Pt (S i).dim) l (onControls σ P C B S)
    (fun i => onBit σ P C B S i j)
  apply (h _).mpr
  exact guardPath_comm _ _ _ (fun g => (h _).mp (bitControl_comm σ P C B ℓ hs j g)) w

theorem bitControl_stabilizer (j : J) (x : Chart.stabilizer 3 (σ j).v) :
    ∃ w : W (Controls r), word (orient motion) w = fixedIncl (σ j) x ∧
      Near l (fun i => word (orient (onControls σ P C B S i)) w * onBit σ P C B S i j)
        (fun i => onBit σ P C B S i j * word (orient (onControls σ P C B S i)) w) := by
  obtain ⟨w,hw⟩ := guards_span (σ j) x
  exact ⟨_,hw,bitControl_word σ P C B ℓ hs j w⟩

end LinearTest.Hon.Generate
