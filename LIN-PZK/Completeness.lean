import Masked
import RawSupport
import BlockShape
import StrategyExtension

/-!
## Section 10.2 with mixed states and POVMs

The strategy existential precedes *both* questions. The full-support
condition in the general lemma is proved for the concrete output below.
-/
noncomputable section
namespace PZK
open LinearTest.Game Simulation
open scoped Classical

theorem hide {G : LCS} {H : Type} [Fintype H] {ℓ : Fin G.vars → H → Bool} {z : Fin G.vars}
    (hp : attained G) (hfull : Function.Surjective G.draw)
    (inj : Function.Injective ℓ) (hz : ℓ z = zeroLabel)
    (shape : ∀ r, Shape ℓ z (G.port r) (G.rhs r)) (pin : ∃ r, G.arity r = 1) :
    ∃ T : Strategy G, score T = 1 ∧ Exact T (rule G z) := by
  obtain ⟨S,hs⟩ := hp
  obtain ⟨T,ht⟩ := masked_strategy S ℓ
  refine ⟨T,exact_of_tests T (rule G z) (fun r u F => ?_) (fun r i c => ?_)⟩
  · exact (ht r u F).trans (exact_game S hs hfull inj hz shape pin r u F)
  · exact successful_simulation (shape r) i c

open Blocks in
theorem lemma_10_5 (G : LCS) (h : ArityFour G) (hp : attained G) :
    ∃ T : Strategy (game G h), score T = 1 ∧ Exact T (rule (game G h) (pin G)) :=
  hide (game_attained G h hp) (game_surj G h) (label_inj G)
    (label_pin G) (shape G h) (pin_exists G h)
end PZK
