import Recovery.ConcreteNames
import Recovery.Families
import Recovery.HonEquations
import Recovery.HonConcrete
import Recovery.TSL3

/-! Focus results for a concrete, input-independent structural sampler.
The game is defined before choosing a language. The assumption-free
positive result and the conditional two-sided result are separate. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
set_option synthInstance.maxSize 4096
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8
open Hon.Generate
open scoped Classical BigOperators Topology
set_option maxHeartbeats 350000

variable (W : Universal) (p : ℕ) [Fact p.Prime]
variable (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

theorem complete (h2 : (2 : ZMod p) ≠ 0) (i : ℕ) :
    Game.ArityFour (family W p R C Z i) ∧
      (halts i → Game.attained (family W p R C Z i)) :=
  ⟨(checks W p R C Z).arity i,
    perfect W (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C) h2 i⟩

local instance threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- An actual game on every machine, including index zero. No soundness
claim for the empty optional lists. Mandatory checks are still present. -/
def exampleFamily : ℕ → Game.LCS :=
  family univPoly 3 ⟨∅,∅⟩ ∅ ∅

theorem example_complete (i : ℕ) :
    Game.ArityFour (exampleFamily i) ∧ (halts i → Game.attained (exampleFamily i)) :=
  complete univPoly 3 ⟨∅,∅⟩ ∅ ∅ (by decide) i

/-- Unsolved premises are separated at the group, matrix and local-code
levels. There is no hypothesis of a perfect strategy or a uniform gap. -/
theorem criterion (h2 : (2 : ZMod p) ≠ 0)
    (hg : RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤)
    (ha : FixedApproximate W p R C Z)
    (hl : Local (checks W p R C Z) layout p) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (∀ i, Game.ArityFour (family W p R C Z i)) ∧
      (∀ i, halts i → Game.attained (family W p R C Z i)) ∧
      (∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s) ∧
      Compiles (family W p R C Z) s := by
  letI : Fintype (checks W p R C Z).K :=
    inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  exact conditional W (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)
    Kazhdan.sl3_property h2 (reads_relations W p R C Z) hg ha hl

end LinearTest.Recovery
