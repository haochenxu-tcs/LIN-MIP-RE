import Advance.ClockRealized
import Recovery.Bundle

/-! Timing and uniform access for a concrete structural family. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
set_option Elab.async false
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Hon.Generate
open scoped Classical

theorem real_book (W : Universal) (p : ℕ) [Fact p.Prime] {U : Type} [Fintype U]
    (A : Hon.System 8 (Table8.arity W.H) (Keys W) U) :
    Time.Clock.Realized W.H A p ((A.presentation (book W) scale).verifier p) :=
  Time.Clock.realized_of_eq W.H A p _ (same_game W p A)

def RealSystem (W : Universal) (p : ℕ) [Fact p.Prime]
    {U : Type} [Fintype U] [AddCommGroup U] [Module (ZMod p) U]
    (D : U →ₗ[ZMod p] Hon.Lift.TwoRing 8 p (Keys W))
    (R : Hon.Relators 8 (Keys W) (Hon.Panel.Coeff p U)) (C : Hon.Lift.Laws D)
    (G : ℕ → Game.LCS) : Prop := Time.Clock.Realized W.H (sys W D R C) p G

theorem real_system (W : Universal) (p : ℕ) [Fact p.Prime]
    {U : Type} [Fintype U] [AddCommGroup U] [Module (ZMod p) U]
    (D : U →ₗ[ZMod p] Hon.Lift.TwoRing 8 p (Keys W))
    (R : Hon.Relators 8 (Keys W) (Hon.Panel.Coeff p U)) (C : Hon.Lift.Laws D) :
    RealSystem W p D R C (games W D R C) :=
  real_book W p (sys W D R C)

theorem family_real (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p) :
    RealSystem W p (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)
      (family W p R C Z) :=
  real_system W p (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)

end LinearTest.Recovery
