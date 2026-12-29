import ProgramRuntime
import Reduction
import Mathlib.Data.List.OfFn

/-! End-to-end formulation using numerical public names and actual bit lists. -/
noncomputable section
namespace PZK
open LinearTest.Game Blocks Simulation
open scoped BigOperators Classical

/-- The three-coin distribution on public names is the Born distribution.
Neither the equivalence on tapes nor an inverse name map is an input to P. -/
theorem physical_law {F : Family} (I : Indexed F) {P : Binary.Program}
    (hc : P.Correct I.sampler) (w : OneFour F) (h : ∀ x, ArityFour (F x))
    (x : Word) (T : Strategy (F x))
    (he : Exact T (Simulator.three.answer (.indexed I w) h x)) :
    ∀ r u a b, born T.state (T.alice r) (T.bob u) a b =
      𝔼 c : Coins, if P.simulate x ((I.public x).row r).val ((I.public x).col u).val c =
        (List.ofFn a,b) then (1:ℝ) else 0 := by
  intro r u a b
  rw [he, ← Finset.univ_product_univ, Finset.expect_product]
  symm
  refine Eq.trans (Fintype.expect_const (ι := Sampling.Tape 0) _).symm ?_
  apply Finset.expect_congr rfl
  intro t _
  apply Finset.expect_congr rfl
  intro c _
  have hs := Binary.Program.simulate_correct I hc x w h r u (t,c)
  dsimp only at hs
  rw [hs]
  simp only [Prod.mk.injEq, List.ofFn_injective.eq_iff,Prod.ext_iff]

/-- The family transformation can be used for a language, a promise, or even
a sequence of unrelated games. No yes/no hypotheses enter program selection. -/
theorem physical_simulation {F : Family} (u : Uniform F) (h : ∀ x, ArityFour (F x))
    (hs : Sharp F) :
    let U := transform F h
    ∃ (I : Indexed U) (P : Binary.Program) (C D : ℕ), P.Correct I.sampler ∧
      (∀ x, P.time x ≤ C * (x.length + 1)^D) ∧
      ∀ x, attained (F x) → ∃ T : Strategy (U x), score T = 1 ∧
        ∀ r v a b, born T.state (T.alice r) (T.bob v) a b =
          𝔼 c : Coins, if P.simulate x ((I.public x).row r).val ((I.public x).col v).val c =
            (List.ofFn a,b) then (1:ℝ) else 0 := by
  intro U
  obtain ⟨I⟩ := program u h (hs.transform h)
  obtain ⟨P,C,D,ok,time⟩ := Binary.indexed_time I
  refine ⟨I,P,C,D,ok,time,fun x hx => ?_⟩
  have w : OneFour U := fun y => game_arity _ (h y)
  have hw : ∀ y, ArityFour (U y) := fun y r => by rcases w y r with he | he <;> omega
  obtain ⟨T,ht,he⟩ := lemma_10_5 _ (h x) hx
  have hh := Simulator.three_exact (.indexed I w) hw x (shape _ (h x)) T he
  exact ⟨T,ht,physical_law I ok w hw x T hh⟩

end PZK
