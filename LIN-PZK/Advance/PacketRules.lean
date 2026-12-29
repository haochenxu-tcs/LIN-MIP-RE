import Advance.PacketPrepare
import Advance.LocalSurvey
import Advance.PathReadout
import Advance.PathBits
/-! The local code conclusion for one ordinary sequence. The component
sequence may be chosen after the tower, even if its relative weights vanish.
The same tower admits partial matchings for every tested control. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 680000
set_option Elab.async false
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity
open Panel Pruning Star
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) {f : ℕ → ℕ}
    {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent r J) p δ η)


theorem rules_survey (hs : ((concrete k p σ P C).presentation B ℓ).Readout R atTop S d)
    (hc : phiC r p J ⊆ C) (hp : Repair.Flags.Sufficient (exponent r J) p δ η)
    {E : Type} [Countable E] (F : E → ∀ i, Pt (S i).dim → ℝ)
    (hn : ∀ j i x, 0 ≤ F j i x) (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) atTop (𝓝 0)) :
    ∃ h : ℝ, ∃ T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) atTop,
      ∃ (ρ ε : ℕ → ℝ) (N : Path.Network T (onControls σ P C B S) ρ),
        Path.Regulated N.G ε ∧ Path.Remembers T (onControls σ P C B S) (onBit σ P C B S) ∧
        Path.Represents N.G (onBit σ P C B S) ∧ Survey σ P C B S T η ∧ ∀ j, T.Tracks (F j) := by
  let toolsF : E ⊕ Three → ∀ i, Pt (S i).dim → ℝ := Sum.elim F (testColor σ P C B S)
  have tN : ∀ j i x, 0 ≤ toolsF j i x := by
    rintro (j|a) i x
    · exact hn j i x
    · exact (Repair.ind_mem _).1
  have tF : ∀ j, Tendsto (fun i => 𝔼 x, toolsF j i x) atTop (𝓝 0) := by
    rintro (j|a)
    · exact hf j
    · apply Tendsto.congr' _ (root_affine σ P C B ℓ hs a)
      filter_upwards with i
      exact (Corners.ChamberSlots.avg_ind
        {x | ¬AffineWord (rootColor σ P C B S a i x)}).symm
  obtain ⟨a,ha,D,ρ,ε,G,hD,ht,hG,hmem,hrep⟩ :=
    readoutNetwork σ P C B ℓ hs hc le_rfl toolsF tN tF
  have hcol : ColorTests σ P C B S D := fun j => ht (.inr j)
  exact ⟨a,D,ρ,ε,G,hG,hmem,hrep,assemble_survey σ P C B ℓ hs hc hp ha hD hcol,
    fun j => ht (.inl j)⟩

end LinearTest.Hon.FiniteImage
