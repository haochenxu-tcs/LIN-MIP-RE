import Advance.UnitSolved
import Recovery.Ordinary

/-! The matrix input to arithmetic recovery for the concrete game.
The proof works for every allowed ultrafilter on the given sequence. -/
noncomputable section
namespace LinearTest.Recovery
open Filter Draw Draw.Plan Draw.Plan.Presentation Table8 Internal
open scoped Classical Topology Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] Hon.System.time Hon.System.span
variable {r k L p : ℕ} {O : Type} [Fact p.Prime] {P : ℕ → Plan r k O}
  (D : Presentation P L) [Fintype D.K]

theorem unit_first {E : Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Presented E) ⊤)
    (R : MatrixData P p) (hr : D.small R) (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop) :
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    ∃ C : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
      (∀ i, starClosed (C i)) ∧ First (U : Filter ℕ) C (D.unitary R) := by
  letI : Nonempty D.K := ⟨D.mark⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  letI : ∀ i, Nonempty (R i).n := fun i => Fintype.card_pos_iff.mp (R i).positive
  have hc : Test.Presents D.tests (fun j i => .inl (D.g j i)) E := he
  have hs : Solves (U : Filter ℕ) (D.unitary R) E := hc.solves (y:=D.y) R hr hu
  exact hs.reconstruct hu hg

theorem unit_approximate {E : Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Presented E) ⊤) : Approximate D p := by
  intro e R hr
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  letI : ∀ i, Nonempty (R i).n := fun i => Fintype.card_pos_iff.mp (R i).positive
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hc : Test.Presents (D.along e).tests (fun j i => .inl ((D.along e).g j i)) E :=
    covered_along D he e
  have hs : Solves (U : Filter ℕ) ((D.along e).unitary R) E :=
    hc.solves (y:=(D.along e).y) R hr hu
  obtain ⟨C,hC,hL⟩ := hs.uniform_rounding hu hg
  refine ⟨U,hu,fun L hl => ?_⟩
  obtain ⟨b,hb,hb',hrd⟩ := hL L hl
  exact ⟨b,hb,Eventually.of_forall hb',C,hC,hrd⟩

theorem unit_matrix_step {E : Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Presented E) ⊤) : MatrixStep D p :=
  matrix_step D he hg (unit_approximate D he hg)

variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

theorem unit_algebras
    (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤) :
    Algebras W p R C Z := by
  letI : Fintype (checks W p R C Z).K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  exact unit_matrix_step (checks W p R C Z) (reads_relations W p R C Z) hz

end LinearTest.Recovery
