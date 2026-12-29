import Recovery.Sequential
import Recovery.FromStrategies

/-! Consequences for the very same tuple of matrices. A failure
of soundness has to pass both the uniform improvement test and a
countable diagonal selection, or else internality must already fail. -/
noncomputable section
namespace LinearTest.Recovery
open Filter Finset Draw Draw.Plan Draw.Plan.Presentation Framing ChartsRecovery
open Table8 Internal Reduction
open scoped Classical Topology Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {r k L p : ℕ} {O : Type} [Fact p.Prime] {P : ℕ → Plan r k O}
  (D : Presentation P L) [Fintype D.K]

def Improving (R : MatrixData P p) (U : Ultrafilter ℕ) : Prop :=
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  ∃ (κ : ℝ) (α : ℕ → ℝ) (Q : ∀ i, Matrix (R i).n (R i).n ℂ),
    0 < κ ∧ (∀ i, 0 < α i) ∧ Tendsto α (U : Filter ℕ) (𝓝 0) ∧
    ∀ i, Improvement.Improved (fun j => D.unitary R j i) κ (α i) (Q i)

/-- The obstruction makes no reference to a language or a winning probability. -/
def Failure (V : O → Shape r) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p), (D.along e).small R ∧
    ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      Improving (D.along e) R U ∧
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
      ∀ Z : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i, starClosed (Z i)) → Frame.Represents (U : Filter ℕ) Z ((D.along e).unitary R) →
        ∃ (S : ∀ i, (P (e i)).Points p) (d : ℕ → ℝ),
          (D.along e).Readout R (U : Filter ℕ) S d ∧ Persists (P ∘ e) V S (U : Filter ℕ)

theorem force_failure [Fintype O] (h2 : (2 : ZMod p) ≠ 0)
    {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F) (hL : Draw.width F ≤ L)
    {E : Equations D.K} (he : covered D E) (hg : RelativeT.Property (Presented E) ⊤)
    {V : O → Shape r} (ha : UniformGuards D V p)
    (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (D.verifier p (e i)))
    (hs : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0))
    (hn : ∀ χ : ℕ → ℕ, StrictMono χ → ¬ Common ((P ∘ e) ∘ χ) V atTop) :
    Failure D V p := by
  obtain ⟨R,hr,hread⟩ := (D.along e).strategy_points (p := p) Kazhdan.sl3_property
    (fun i => hF (e i)) hL B hs
  refine ⟨e,R,hr,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro U hu
  have hc : Test.Presents (D.along e).tests
      (fun j i => .inl ((D.along e).g j i)) E := covered_along D he e
  have h : Solves (U : Filter ℕ) ((D.along e).unitary R) E :=
    hc.solves (y := (D.along e).y) R hr hu
  refine ⟨h.improvement hu hg,?_⟩
  intro Z hz hf
  obtain ⟨S,d,hS⟩ := hread (U : Filter ℕ) hu Z hz hf
  obtain ⟨b,hb,hl,ht⟩ := ha e R _ S d hS
  exact ⟨S,d,hS,no_further h2 (fun i => hF (e i)) hu hS hb hl ht hn⟩

theorem gap_or_failure (W : Universal) (t : ℕ → ℕ) (Y : Type) [Fintype Y]
    (D : Presentation (machineFamily W.H t Y) L) [Fintype D.K]
    (h2 : (2 : ZMod p) ≠ 0) (hL : Draw.width (univ.image Table8.move) ≤ L)
    {E : Equations D.K} (he : covered D E) (hg : RelativeT.Property (Presented E) ⊤)
    (ha : UniformGuards D layout p) :
    (∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ i, ¬ halts i → Game.value (D.verifier p i) ≤ s) ∨
      Failure D layout p := by
  rw [uniform_gap_iff]
  by_cases hh : ∃ (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (D.verifier p (e i))),
    (∀ i, ¬ halts (e i)) ∧ Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)
  · right
    obtain ⟨e,B,hn,hs⟩ := hh
    apply force_failure D h2 (fun i => sampler_steps W.H i (t i) Y) hL he hg ha e B hs
    intro χ _ h
    obtain ⟨i,hi⟩ := (common_decode W t Y (e ∘ χ) (l := atTop) h).exists
    exact hn (χ i) hi.2
  · exact Or.inl hh

end LinearTest.Recovery
