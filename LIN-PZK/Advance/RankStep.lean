import Advance.RankConcrete
import Recovery.Ordinary

/-! The remaining reconstruction problem for the doubled lazy channels.
No reconstruction theorem is assumed elsewhere in the derivation of these lifts.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Filter
open scoped Matrix Topology

def WalkReconstruction : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J]
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    (U : Ultrafilter ℕ) (_ : (U : Filter ℕ) ≤ atTop)
    (b : ℕ → ℕ) (_ : Tendsto b (U : Filter ℕ) atTop)
    (w : J → ∀ i, unitaryGroup (X i) ℂ),
    ScalarWalk U w b → WalkIdempotent U w b →
    ∃ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ),
      (∀ i, starClosed (C i)) ∧ Rounds U w b C

theorem DiagonalLifts.algebras {J : Type} [Fintype J] [Nonempty J]
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ}
    (h : DiagonalLifts U u) (hu : (U : Filter ℕ) ≤ atTop) (hrec : WalkReconstruction) :
    ∃ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ),
      (∀ i, starClosed (C i)) ∧ First (U : Filter ℕ) C u := by
  obtain ⟨_,b,v,_,_,hb,_,_,_,hs,hi,hiff⟩ := h
  obtain ⟨C,hC,hr⟩ := hrec U hu b hb v hs hi
  exact ⟨C,hC,(hiff C hC).mpr hr⟩

end LinearTest.Internal.Improvement
namespace LinearTest.Recovery
open Filter Draw Draw.Plan Draw.Plan.Presentation Internal Internal.Improvement
open scoped Classical Topology Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {r k L p : ℕ} {O : Type} [Fact p.Prime] {P : ℕ → Plan r k O}
  (D : Presentation P L) [Fintype D.K]

/-- Same matrix data and same free ultrafilter as in the improvement input. -/
theorem rank_matrix_step {E : Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Presented E) ⊤) (hrec : WalkReconstruction) :
    MatrixStep D p := by
  intro e R hr h
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  letI : ∀ i, Nonempty (R i).n := fun i => Fintype.card_pos_iff.mp (R i).positive
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hl := Improving.diagonal (D.along e) (R:=R) (h U hu) hr hu (covered_along D he e) hg
  obtain ⟨C,hC,hf⟩ := DiagonalLifts.algebras hl hu hrec
  exact ⟨U,hu,C,hC,hf.represents hC⟩

end LinearTest.Recovery

