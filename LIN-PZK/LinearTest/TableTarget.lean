import LinearTest.TableGame

/-! # Combined result for all recursively enumerable predicates

The quantifiers on the presentation, auxiliary checks, and analytic data
are intentional. This theorem does not construct that presentation or
prove internality or geometric reconstruction for its output. -/
noncomputable section
namespace LinearTest.Table8
open Draw Draw.Plan Draw.Plan.Presentation Finset Filter ChartsRecovery
open scoped BigOperators Classical Matrix Topology

def sampler {k : ℕ} (H : PolyGate.Poly k) (E t : ℕ) (U : Type) [Fintype U] :=
  padded t U (instancePlan H E)

theorem sampler_steps {k : ℕ} (H : PolyGate.Poly k) (E t : ℕ) (U : Type) [Fintype U] :
    (sampler H E t U).Fixed (univ.image move) :=
  padded_fixed _ _ _ (steps H _ _)

theorem re_verifier :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ A : List Bool → Prop, REPred A →
    ∃ (e B : List Bool → ℕ) (K : ℕ), Primrec e ∧ Primrec B ∧
      (∀ x, 0 < e x ∧ B x = 2 ^ ((e x).log2 + 1) ∧ 1 < B x ∧ e x < B x ∧
        (B x).log2 ≤ K + 60 * x.length) ∧
      ∀ (x : ℕ → List Bool) (t : ℕ → ℕ) (U : Type) [Fintype U],
      let P := fun i => sampler H (e (x i)) (t i) U
      (∀ i, (A (x i) → Yes H (P i)) ∧ (¬A (x i) → No H (P i))) ∧
      ∀ (L p : ℕ) [Fact p.Prime] (D : Presentation P L),
        (2 : ZMod p) ≠ 0 → Draw.width (univ.image move) ≤ L →
        (∀ i, Game.ArityFour (D.verifier p i)) ∧
        (∀ i, D.y i = .inl none → A (x i) →
          ∀ N : ℕ, 0 < N → ∃ (M : ℕ) (_ : NeZero M), 1024 ∣ M ∧ N ∣ M ∧
          ∃ f : (P i).HonestTable layout M, (P i).Exact layout M f ∧
            ∀ aux : (P i).Auxiliary M p,
              (∀ z, (P i).passes layout M p f aux (D.v i z)) →
              (P i).Anchored layout M p f aux (D.name i) → Game.attained (D.verifier p i)) ∧
        (RelativeT.Property Gamma ⊤ →
          ∀ B' : ∀ i, Game.Strategy (D.verifier p i),
          Tendsto (fun i => 1 - Game.score (B' i)) atTop (𝓝 0) →
          ∃ R : MatrixData P p, D.small R ∧
            letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
            letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
            ∀ (l : Filter ℕ), l ≤ atTop →
            ∀ Z : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
              (∀ i M, M ∈ Z i → Mᴴ ∈ Z i) → Frame.Represents l Z (D.unitary R) →
              ∃ (S : ∀ i, (P i).Points p) (d : ℕ → ℝ), D.Readout R l S d ∧
                ∀ (G : ∀ i, Geometry (S i)) (δ C : ℝ),
                  0 < δ → δ ≤ 1 → 0 ≤ C → Fits P layout S G δ C l →
                    ∀ᶠ i in l, A (x i)) := by
  obtain ⟨k,H,h⟩ := re_bits
  refine ⟨k,H,fun A hA => ?_⟩
  obtain ⟨e,B,K,he,hB,hb,hc⟩ := h A hA
  refine ⟨e,B,K,he,hB,hb,?_⟩
  intro x t U _ P
  have hyes (i) (hi : A (x i)) : Yes H (P i) :=
    padded_yes (t i) U _ ((hc _).1.mp hi)
  have hno (i) (hi : ¬A (x i)) : No H (P i) :=
    padded_no (t i) U _ ((hc _).2.mp hi)
  refine ⟨fun i => ⟨hyes i,hno i⟩,?_⟩
  intro L p _ D h2 hL
  have hF : ∀ i, (P i).Fixed (univ.image move) := fun i => sampler_steps H (e (x i)) (t i) U
  refine ⟨fun i => D.arity i,fun i hmark hi =>
    yes_strategy D i h2 (hF i) hL hmark (hyes i hi),?_⟩
  intro ht B' hs
  obtain ⟨R,hr,hR⟩ := strategy_eventual D ht h2 hF hL B' hs
  refine ⟨R,hr,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro l hl Z hz hrep
  obtain ⟨S,d,hS,hs'⟩ := hR l hl Z hz hrep
  refine ⟨S,d,hS,?_⟩
  intro G δ C hd hd' hc hg
  filter_upwards [hs' G δ C hd hd' hc hg] with i hi
  exact by_contra fun hn => hi (hno i hn)

end LinearTest.Table8
