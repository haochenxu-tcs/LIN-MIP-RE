import Advance.Stages
import Advance.UnitFinal
/-! From arbitrary finite strategies, varying machines and dimensions
to ordinary readouts on the very same subsequence. No matrix lifting,
commutant or stationarity assumption is imposed on the players. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8
open Hon.Generate Hon.FiniteImage Internal
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option Elab.async false

section
variable {r k L p : ℕ} {O : Type} [Fact p.Prime] {P : ℕ → Plan r k O}
    (D : Presentation P L) [Fintype D.K]

theorem read_strategies {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F)
    (hL : Draw.width F ≤ L) {E : Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Presented E) ⊤) (ha : HasAnchor D)
    (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (D.verifier p (e i)))
    (hs : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ (R : MatrixData (P ∘ e) p) (S : ∀ i, (P (e i)).Points p) (d : ℕ → ℝ)
        (φ : ℕ → ℕ), (D.along e).small R ∧ StrictMono φ ∧
      (D.along (e ∘ φ)).Readout (fun i => R (φ i)) atTop (fun i => S (φ i)) (d ∘ φ) ∧
      PointData (D.along (e ∘ φ)) p (fun i => S (φ i)) (d ∘ φ) := by
  obtain ⟨R,hr,hread⟩ := (D.along e).strategy_points (p := p) Kazhdan.sl3_property
    (fun i => hF (e i)) hL B hs
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  letI : ∀ i, Nonempty (R i).n := fun i => Fintype.card_pos_iff.mp (R i).positive
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hc : Test.Presents (D.along e).tests
      (fun j i => .inl ((D.along e).g j i)) E := covered_along D he e
  have h : Solves (U : Filter ℕ) ((D.along e).unitary R) E :=
    hc.solves (y := (D.along e).y) R hr hu
  obtain ⟨Z,hz,hf⟩ := h.frame_represents hu hg
  obtain ⟨S,d,hS⟩ := hread (U : Filter ℕ) hu Z hz hf
  obtain ⟨φ,hφ,hq⟩ := ordinary_readout _ hu (anchor_along _ ha e) hS
  exact ⟨R,S,d,φ,hr,hφ,hq,points_of_readout _ (anchor_along _ ha (e ∘ φ)) hq⟩
end
variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

def FromPlayers (η : ℝ) : Prop :=
  let A := concrete (arity W.H) p (shapes W) (Hon.install Z R) C
  ∀ (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (family W p R C Z (e i))),
    Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0) →
    ∃ (M : MatrixData (A.pad (book W) ∘ e) p) (S : ∀ i, (A.pad (book W) (e i)).Points p)
        (d : ℕ → ℝ) (φ : ℕ → ℕ), ((checks W p R C Z).along e).small M ∧ StrictMono φ ∧
      ((checks W p R C Z).along (e ∘ φ)).Readout (fun i => M (φ i)) atTop
        (fun i => S (φ i)) (d ∘ φ) ∧
      PointData ((checks W p R C Z).along (e ∘ φ)) p (fun i => S (φ i)) (d ∘ φ) ∧
      Prepared (shapes W) (Hon.install Z R) C ((book W).along (e ∘ φ)) η (fun i => S (φ i))

theorem from_players {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤) :
    FromPlayers W p R C Z η := by
  unfold FromPlayers
  intro A e B hs
  letI : Fintype (checks W p R C Z).K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  let D := sys W (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)
  obtain ⟨M,S,d,φ,hm,hφ,hq,hp'⟩ := read_strategies (checks W p R C Z)
    (fun i => sampler_steps W.H i D.time (Hon.Aux 8 (Keys W) (Labels W p))) (D.le_span scale)
    (reads_relations W p R C Z) hz (actual_anchor W p R C Z) e B hs
  exact ⟨M,S,d,φ,hm,hφ,hq,hp',local_stage W p R C Z hp hc _ _ _ _ hq⟩

end LinearTest.Recovery
