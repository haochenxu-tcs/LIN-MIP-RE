import Advance.ExpandLabels
import Advance.OuterLimits
import LinearTest.SoficQuotient

/-! # Expansion on actual readout points of the cyclic root tests -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000

namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time

abbrev phiMark (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]
    (z : Source r p J) : PhiCover r p J := PresentedGroup.of z

theorem phiMark_generates (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] :
    Subgroup.closure (Set.range (phiMark r p J)) = ⊤ :=
  PresentedGroup.closure_range_of _

theorem phiCountable (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] :
    Countable (PhiCover r p J) := by
  letI : Countable (FreeGroup (Source r p J)) := Sofic.countable_words
  exact (PresentedGroup.mk_surjective (phiR r p J : Set (FreeGroup (Source r p J)))).countable

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)

include hs hc

theorem phiExpand (hl : l ≤ atTop) {D : Type} [Countable D]
    (F : D → ∀ i, Pt (S i).dim → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ h : ℝ, 0 < h ∧ ∃ T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l,
      (∀ g, Near l (fun i => phiPerm σ P C B S i g) (fun i => (T.S i).π g)) ∧
      (∀ j, Near l (fun i => onRoots σ P C B S i j) (fun i => (T.S i).π (phiMark r p J j))) ∧
      (∀ g, T.Tracks (fun i => mismatch (phiPerm σ P C B S i g) ((T.S i).π g))) ∧
      (∀ j, T.Tracks (fun i => mismatch (onRoots σ P C B S i j) ((T.S i).π (phiMark r p J j)))) ∧
      ∀ j, T.Tracks (F j) := by
  letI : Countable (PhiCover r p J) := phiCountable r p J
  letI : ∀ i, Nonempty (Pt (S i).dim) := fun i => by
    apply Fintype.card_pos_iff.mp
    have hp := hs.positive i
    unfold N at hp
    exact_mod_cast hp
  obtain ⟨h,hh,H⟩ := expand_all (phiMark r p J) (phiT r p J) (phiMark_generates r p J)
  exact ⟨h,hh,H hl (phiPerm σ P C B S) (onRoots σ P C B S) (phiPerm_mul σ P C B ℓ hs hc)
    (phiPerm_gen σ P C B ℓ hs hc) F hn hf⟩

end LinearTest.Hon.Generate
