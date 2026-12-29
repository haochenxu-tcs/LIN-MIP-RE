import Advance.LocalSurvey
import Advance.PathReadout
import Advance.PathBits
/-! The local code conclusion for one ordinary sequence. The component
sequence may be chosen after the tower, even if its relative weights vanish.
The same tower admits partial matchings for every tested control. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
set_option Elab.async false
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity
open Panel Pruning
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


theorem assemble_survey (hs : ((concrete k p σ P C).presentation B ℓ).Readout R atTop S d)
    (hc : phiC r p J ⊆ C) (hp : Repair.Flags.Sufficient (exponent r J) p δ η)
    {a : ℝ} (ha : 0 < a) {D : Tower (phiMark r p J) a (fun i => Pt (S i).dim) atTop}
    (hD : Accurate σ P C B S D) (hcol : ColorTests σ P C B S D) :
    Survey σ P C B S D η := by
  have hh := phiMatching σ P C B ℓ hs hc hD.coverClose hD.rootClose ha le_rfl
  refine ⟨ha,hD,hcol,hh,fun _ h' => component_code σ P C B ℓ hs hc hD hp ha hcol h',?_⟩
  haveI : ∀ i, Nonempty (Pt (S i).dim) := fun i => by
    apply Fintype.card_pos_iff.mp
    have h' := hs.positive i
    unfold N at h'
    exact_mod_cast h'
  have H := (D.cover.eventually_lt_const (by norm_num : (0:ℝ) < 1/144)).and
    (hs.signal (1/48) (by norm_num))
  obtain ⟨m,hm⟩ := eventually_atTop.mp H
  have hi := fun n => hm (n+m) (Nat.le_add_left _ _)
  choose A hA using fun n => signal_cell (D.S (n+m))
    (liftColor (S (n+m)).dim (S (n+m)).f) (hi n).1 (hi n).2
  exact ⟨m,A,Eventually.of_forall hA⟩

end LinearTest.Hon.FiniteImage
