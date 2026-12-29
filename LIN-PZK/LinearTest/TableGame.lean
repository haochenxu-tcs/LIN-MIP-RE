import LinearTest.TableRE

/-! # The arithmetic plan inside the actual parity verifier

The horizontal implications here are conditional on structural tests,
matrix internality and geometry, all visible at the points where used.
They do not assert that such data exist for arbitrary point models. -/
noncomputable section
namespace LinearTest.Table8
open Draw Draw.Plan Draw.Plan.Presentation Finset Filter ChartsRecovery
open scoped BigOperators Classical Matrix Topology

variable {k L p : ℕ} {H : PolyGate.Poly k} {P : ℕ → Draw.Plan 8 (arity H) Style}
    [Fact p.Prime]

theorem padded_yes (t : ℕ) (U : Type) [Fintype U] (Q : Draw.Plan 8 (arity H) Style)
    (hy : Yes H Q) : Yes H (padded t U Q) := by
  intro N hN
  obtain ⟨M,hM,h1,h2,f,hf⟩ := hy N hN
  exact ⟨M,hM,h1,h2,f,padded_exact t U Q layout M f hf⟩

theorem padded_no (t : ℕ) (U : Type) [Fintype U] (Q : Draw.Plan 8 (arity H) Style)
    (hn : No H Q) : No H (padded t U Q) := by
  intro M hM f
  rw [padded_law]
  exact hn M f

theorem yes_strategy (D : Presentation P L) (i : ℕ) (h2 : (2 : ZMod p) ≠ 0)
    (hF : (P i).Fixed (univ.image move)) (hL : Draw.width (univ.image move) ≤ L)
    (hmark : D.y i = .inl none) (hy : Yes H (P i)) :
    ∀ N : ℕ, 0 < N → ∃ (M : ℕ) (_ : NeZero M), 1024 ∣ M ∧ N ∣ M ∧
      ∃ f : (P i).HonestTable layout M, (P i).Exact layout M f ∧
        ∀ aux : (P i).Auxiliary M p,
          (∀ z, (P i).passes layout M p f aux (D.v i z)) →
          (P i).Anchored layout M p f aux (D.name i) → Game.attained (D.verifier p i) := by
  intro N hN
  obtain ⟨M,hM,h1,h2',f,hf⟩ := hy N hN
  exact ⟨M,hM,h1,h2',f,hf,fun aux hv ha =>
    verifier_attained layout M p D i h2 hF hL hmark f hf aux hv ha⟩

theorem strategy_eventual (D : Presentation P L) (ht : RelativeT.Property Gamma ⊤)
    (h2 : (2 : ZMod p) ≠ 0)
    (hF : ∀ i, (P i).Fixed (univ.image move)) (hL : Draw.width (univ.image move) ≤ L)
    (B : ∀ i, Game.Strategy (D.verifier p i))
    (hB : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ R : MatrixData P p, D.small R ∧
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
      ∀ (l : Filter ℕ), l ≤ atTop →
      ∀ Z : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i M, M ∈ Z i → Mᴴ ∈ Z i) →
        Frame.Represents l Z (D.unitary R) →
        ∃ (S : ∀ i, (P i).Points p) (d : ℕ → ℝ), D.Readout R l S d ∧
          ∀ (G : ∀ i, Geometry (S i)) (δ C : ℝ),
            0 < δ → δ ≤ 1 → 0 ≤ C → Fits P layout S G δ C l →
              ∀ᶠ i in l, ¬ No H (P i) := by
  obtain ⟨R,he,hr⟩ := D.strategy_tables ht h2 hF hL B hB
  refine ⟨R,he,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro l hl Z hz hrep
  obtain ⟨S,d,hS,h⟩ := hr l hl Z hz hrep
  refine ⟨S,d,hS,?_⟩
  intro G δ C hd hd' hc hg
  obtain ⟨M,hM,f,hf⟩ := h layout G δ C hd hd' hc hg
  filter_upwards [hf.eventually_lt_const (by norm_num : (0:ℝ) < 1/10^22)] with i hi
  exact fun he => not_lt.mpr hi.le (he (M i) (f i))

end LinearTest.Table8
