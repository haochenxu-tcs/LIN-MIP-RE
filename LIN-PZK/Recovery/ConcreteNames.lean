import Recovery.FamilyDefs
import Recovery.HonEquations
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
-- Use the same equality decision as the construction with abstract J.
-- This avoids expanding a case split for each wire in a proof-irrelevant comparison.
scoped instance (priority := high) keyDec (W : Universal) : DecidableEq (Keys W) :=
  Classical.typeDecidableEq _
abbrev Labels := H 8 p (Keys W)
abbrev Dir := directionMap 8 p (Keys W)
abbrev Lists := Hon.Relators 8 (Keys W) (Labels W p)
abbrev OuterLists := Hon.Lift.Laws (Dir W p)
abbrev Ix := Hon.Outer 8 (Keys W) (Labels W p)
abbrev Relations := Finset (Hon.Equation (Ix W p))

variable (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

abbrev checks := tests W (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)

def family := games W (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)
 
abbrev FixedApproximate : Prop :=
  letI : Fintype (checks W p R C Z).K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  Approximate (checks W p R C Z) p

theorem reads_relations : covered (checks W p R C Z) (Hon.equations Z) :=
  Hon.concrete_presents (book W) p (shapes W) Z R C scale

end LinearTest.Recovery
