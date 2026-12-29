import UniformProof
import Recovery.FrSequence

/-! Soundness reduction for a fixed presentation. The two missing analytic
inputs are explicit. The first one concerns rounding slow powers of a matrix
channel to finite-dimensional conditional expectations. The second concerns
unframed transport on local codes. Neither input mentions arithmetic
tables, winning probabilities, or a halting condition. -/
noncomputable section
namespace LinearTest.Recovery
set_option synthInstance.maxSize 4096
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Framing
open scoped BigOperators Classical Matrix Topology

variable {r k p L : ℕ} {O : Type} [Fact p.Prime] {P : ℕ → Plan r k O}
    (D : Presentation P L)

scoped instance alongFinite [Fintype D.K] (e : ℕ → ℕ) : Fintype (D.along e).K :=
  inferInstanceAs (Fintype D.K)

scoped instance alongNonempty (e : ℕ → ℕ) : Nonempty (D.along e).K := ⟨D.mark⟩

def covered (E : Internal.Equations D.K) : Prop :=
  Test.Presents D.tests (fun j i => .inl (D.g j i)) E

theorem covered_along {E : Internal.Equations D.K} (h : covered D E) (e : ℕ → ℕ) :
    covered (D.along e) E := by
  intro x hx
  obtain ⟨c,hc⟩ := h x hx
  exact ⟨c,fun i => hc (e i)⟩

/-- The cut-off L is set by the spectral argument, not by the rounding
premise. Both limits and eventual inequalities use the same ultrafilter. -/
def Approximate [Fintype D.K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ e : ℕ → ℕ, ∀ R : MatrixData (P ∘ e) p, (D.along e).small R →
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∀ L : ℕ → ℕ, Tendsto L (U : Filter ℕ) atTop →
      ∃ b : ℕ → ℕ, Tendsto b (U : Filter ℕ) atTop ∧ (∀ᶠ i in (U : Filter ℕ), b i ≤ L i) ∧
      ∃ Z : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i, Internal.starClosed (Z i)) ∧ Internal.Rounds U ((D.along e).unitary R) b Z

theorem subalgebras [Fintype D.K] {E : Internal.Equations D.K} (he : covered D E)
    (ht : RelativeT.Property (Internal.Presented E) ⊤)
    (ha : Approximate D p) (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p)
    (hr : (D.along e).small R) :
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ Z : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i, Internal.starClosed (Z i)) ∧
        Frame.Represents (U : Filter ℕ) Z ((D.along e).unitary R) := by
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  obtain ⟨U,hU,h⟩ := ha e R hr
  have hc : Test.Presents (D.along e).tests
      (fun j i => .inl ((D.along e).g j i)) E := covered_along D he e
  have hs : Internal.Solves (U : Filter ℕ) ((D.along e).unitary R) E :=
    hc.solves (y := (D.along e).y) R hr hU
  obtain ⟨L,hL,hlim⟩ := hs.rounding_iff hU ht
  obtain ⟨b,hb,hb',Z,hZ,hz⟩ := h L hL
  exact ⟨U,hU,Z,hZ,((hlim b hb hb' Z hZ).mpr hz).represents hZ⟩

def Local (V : O → Shape r) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p), (D.along e).small R →
    ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
    ∀ (S : ∀ i, (P (e i)).Points p) (d : ℕ → ℝ),
      (D.along e).Readout R (U : Filter ℕ) S d →
      ∃ (T : ∀ i, (P (e i)).Points p) (G : ∀ i, Geometry (T i)) (A : ∀ i, Connection (G i)) (δ C : ℝ),
        Tendsto (fun i => (T i).error (D.v (e i)) (D.u (e i))) (U : Filter ℕ) (𝓝 0) ∧
        0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C ∧ Budgets (P ∘ e) V T G A δ C (U : Filter ℕ)

/-- One common period and a single family of tables per instance. There
is no lower bound on the mass of an individual rank. -/
theorem recover [Fintype D.K] [Fintype O]
    (ht : RelativeT.Property Gamma ⊤)
    (h2 : (2 : ZMod p) ≠ 0)
    {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F) (hL : Draw.width F ≤ L)
    {E : Internal.Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Internal.Presented E) ⊤)
    (ha : Approximate D p) (V : O → Shape r) (hl : Local D V p)
    (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (D.verifier p (e i)))
    (hs : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ Common (P ∘ e) V (U : Filter ℕ) := by
  have hF' : ∀ i, ((P ∘ e) i).Fixed F := fun i => hF (e i)
  obtain ⟨R,hr,hread⟩ := (D.along e).strategy_points (p := p) ht hF' hL B hs
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  obtain ⟨U,hU,Z,hZ,hR⟩ := subalgebras D he hg ha e R hr
  obtain ⟨S,d,hS⟩ := hread (U : Filter ℕ) hU Z hZ hR
  obtain ⟨T,G,A,δ,C,he',hd,hd',hc,h⟩ := hl e R hr U hU S d hS
  exact ⟨U,hU,Framing.common (P ∘ e) V T G A ht hU h2 hd hd' hc hF'
    (D.along e).v (D.along e).u he' h⟩

end LinearTest.Recovery
