import Recovery.Programs
import Recovery.HonRepresentation

/-! A fixed game family on all inputs. The finite lists of relators are
chosen before the machine, and each relator is checked against a concrete
integral group. There are no approximate-soundness hypotheses in the
attainment theorem. -/
noncomputable section
namespace LinearTest.Recovery
set_option synthInstance.maxSize 4096
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8
open scoped BigOperators Classical Matrix Topology
set_option maxHeartbeats 2200000

variable (W : Universal)

abbrev Keys := Token W.H × Fin 101

def book : Hon.Family 8 (arity W.H) Style (Keys W) where
  plan := instancePlan W.H
  e _ := Equiv.refl _
  zero _ := rfl

def shapes (b : Keys W) := layout (view W.H b.1)

def scale := Draw.width (univ.image Table8.move)

variable {p : ℕ} [Fact p.Prime] {U : Type} [Fintype U] [AddCommGroup U] [Module (ZMod p) U]
    (D : U →ₗ[ZMod p] Hon.Lift.TwoRing 8 p (Keys W))
    (R : Hon.Relators 8 (Keys W) (Hon.Panel.Coeff p U)) (C : Hon.Lift.Laws D)

abbrev sys := Hon.Lift.full D (arity W.H) (shapes W) R C

abbrev tests := (sys W D R C).presentation (book W) scale

def games := (tests W D R C).verifier p

theorem four (i : ℕ) : Game.ArityFour (games W D R C i) :=
  (tests W D R C).arity i

end LinearTest.Recovery
