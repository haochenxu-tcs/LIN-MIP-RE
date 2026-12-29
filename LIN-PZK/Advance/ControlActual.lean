import Advance.ControlSubst

/-! Conjugation by an arbitrary fixed word of controls. The expanded
root word is fixed before choosing any readout or asymptotic sequence.
Only the elementary two-way substitution tests are used at this stage. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 320000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]

def switchRoot (z : Controls r × Bool) (j : Source r p J) : W (Source r p J) :=
  (chart_expression (p:=p) (J:=J) (if !z.2 then (motion z.1)⁻¹ else motion z.1)
    j.1 (j.2,j.2 none)).choose

def switched (w : W (Controls r)) (t : W (Source r p J)) :=
  OuterKit.expandBy switchRoot w t

end LinearTest.Hon.Generate
