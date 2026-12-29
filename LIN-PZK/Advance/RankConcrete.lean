import Advance.RankInterface
import Recovery.Failure

/-! Diagonal lifts for the actual strategies on the same matrix sequence. -/
noncomputable section
namespace LinearTest.Recovery
open Filter Draw Draw.Plan Draw.Plan.Presentation Internal Internal.Improvement
open scoped Classical Topology Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {r k L p : ℕ} {O : Type} [Fact p.Prime] {P : ℕ → Plan r k O}
  (D : Presentation P L) [Fintype D.K]

theorem Improving.diagonal {R : MatrixData P p} {U : Ultrafilter ℕ}
    (h : Improving D R U) (hr : D.small R) (hu : (U : Filter ℕ) ≤ atTop)
    {E : Equations D.K} (he : covered D E) (hg : RelativeT.Property (Presented E) ⊤) :
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    DiagonalLifts U (D.unitary R) := by
  letI : Nonempty D.K := ⟨D.mark⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  letI : ∀ i, Nonempty (R i).n := fun i => Fintype.card_pos_iff.mp (R i).positive
  have hc : Test.Presents D.tests (fun j i => .inl (D.g j i)) E := he
  have hs : Solves (U : Filter ℕ) (D.unitary R) E := hc.solves (y:=D.y) R hr hu
  obtain ⟨κ,a,Q,hk,ha,ht,hi⟩ := h
  exact rank_diagonal_lifts hs hu hg hk ha ht hi

theorem rank_strategies {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F)
    (hL : Draw.width F ≤ L) {E : Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Presented E) ⊤)
    (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (D.verifier p (e i)))
    (hs : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ R : MatrixData (P ∘ e) p, (D.along e).small R ∧
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
      ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        DiagonalLifts U ((D.along e).unitary R) := by
  obtain ⟨R,hr,hi⟩ := improve_strategies D Kazhdan.sl3_property hF hL he hg e B hs
  refine ⟨R,hr,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro U hu
  exact Improving.diagonal (D.along e) (R:=R) (hi U hu) hr hu (covered_along D he e) hg

end LinearTest.Recovery
