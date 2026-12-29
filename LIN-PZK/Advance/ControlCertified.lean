import Advance.ControlPacket
import Advance.ControlPreserves

/-! Instantiation of the finite packet on the concrete sequence.
For every kernel vector the corresponding power product commutes
with the tested bit. For all sampled offsets the same assertion holds
for the original raw translation spelling. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 260000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Matrix Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

def controlLimit (S : ∀ i, ((concrete k p σ P C).pad B i).Points p) (l : Filter ℕ) :=
  OuterKit.read (X:=fun i => Pt (S i).dim) l (onControls σ P C B S)

include hs

theorem chart_valid :
    Center.Satisfies (controlLimit σ P C B S l) P.chart := by
  intro a ha
  have h := Lift.chart_limit (directionMap r p J) σ P (required r p J ∪ C) B ℓ hs ⟨a,ha⟩
  simp only [System.runWord,rename_eval] at h
  rw [controlLimit,OuterKit.readWord,← map_one (OuterKit.project (X:=fun i => Pt (S i).dim) l),
      OuterKit.project_iff]
  exact h

theorem guard_fixed (j : J) {x : OuterKit.Limit (fun i => Pt (S i).dim) l}
    (hx : x ∈ Center.guardImage (controlLimit σ P C B S l) (σ j)) :
    Commute x (OuterKit.project l (fun i => onBit σ P C B S i j)) := by
  obtain ⟨v,rfl⟩ := hx
  let w := OuterKit.syntaxOf v
  have h := (commutes_at_limit (X:=fun i => Pt (S i).dim) l (onControls σ P C B S)
    (fun i => onBit σ P C B S i j) (guardPath (σ j) w)).mp
      (bitControl_word σ P C B ℓ hs j w)
  rw [guardPath_eval,OuterKit.syntax_eval] at h
  exact h

variable {F : Finset (Center.Lattice r)} (hf : Center.tests σ F ⊆ P.chart)
include hf

theorem control_certified : Center.Certified σ F (controlLimit σ P C B S l) :=
  Center.certify ((chart_valid σ P C B ℓ hs).mono hf)

theorem kernel_fixed (j : J) (z : Center.Lattice r) (hz : z ᵥ* (σ j).v = 0) :
    Commute (Center.shifts (Center.letter (controlLimit σ P C B S l)) z)
      (OuterKit.project l (fun i => onBit σ P C B S i j)) :=
  guard_fixed σ P C B ℓ hs j ((control_certified σ P C B ℓ hs hf).kernel j z hz)

theorem kernel_offset (j : J) (z : Center.Lattice r) (he : z ∈ F) (hz : z ᵥ* (σ j).v = 0) :
    Near l (fun i => word (orient (onControls σ P C B S i)) (Center.move z) * onBit σ P C B S i j)
      (fun i => onBit σ P C B S i j * word (orient (onControls σ P C B S i)) (Center.move z)) := by
  apply (commutes_at_limit (X:=fun i => Pt (S i).dim) l (onControls σ P C B S)
    (fun i => onBit σ P C B S i j) (Center.move z)).mpr
  have h := kernel_fixed σ P C B ℓ hs hf j z hz
  rw [← (control_certified σ P C B ℓ hs hf).offsets z he] at h
  exact h

end LinearTest.Hon.Generate
