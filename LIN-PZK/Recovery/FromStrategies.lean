import Recovery.Integral
import Recovery.AlgebraImprovement

/-! A direct consequence for a sequence of finite-dimensional strategies.
The output projections are chosen before quantifying over the small-energy
projections to be improved. No rounding or internality input is used. -/
noncomputable section
namespace LinearTest.Recovery
set_option synthInstance.maxSize 4096
open Filter Draw Draw.Plan Draw.Plan.Presentation Internal
open scoped Classical Topology Matrix
variable {r k L p : ℕ} {O : Type} [Fact p.Prime]
    {P : ℕ → Plan r k O} (D : Presentation P L) [Fintype D.K]

theorem improve_strategies (ht : RelativeT.Property Gamma ⊤)
    {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F) (hL : Draw.width F ≤ L)
    {E : Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Presented E) ⊤)
    (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (D.verifier p (e i)))
    (hs : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ R : MatrixData (P ∘ e) p, (D.along e).small R ∧
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
      ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      ∃ (κ : ℝ) (α : ℕ → ℝ) (Q : ∀ i, Matrix (R i).n (R i).n ℂ),
        0 < κ ∧ (∀ i, 0 < α i) ∧ Tendsto α (U : Filter ℕ) (𝓝 0) ∧
        ∀ i, Improvement.Improved (fun j => (D.along e).unitary R j i) κ (α i) (Q i) := by
  have hF' : ∀ i, ((P ∘ e) i).Fixed F := fun i => hF (e i)
  obtain ⟨R,hr,_⟩ := (D.along e).strategy_points (p := p) ht hF' hL B hs
  refine ⟨R,hr,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro U hU
  have hc : Test.Presents (D.along e).tests
      (fun j i => .inl ((D.along e).g j i)) E := covered_along D he e
  have h : Solves (U : Filter ℕ) ((D.along e).unitary R) E :=
    hc.solves (y := (D.along e).y) R hr hU
  exact h.improvement hU hg

end LinearTest.Recovery
