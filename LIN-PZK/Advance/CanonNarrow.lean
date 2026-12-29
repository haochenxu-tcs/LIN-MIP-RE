import Advance.CanonDirect
import Advance.CanonFamily

/-! The recovery game on every marked binary input is implemented
by one clocked finite-alphabet verifier of arity at most four. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 420000
set_option Elab.async false
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Hon.Generate
open scoped Classical

theorem narrow_family (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)
    (har : ∀ i, Game.ArityFour (family W p R C Z i)) :
    Language.Narrow (family W p R C Z ∘ Reduction.payload) :=
  Time.Clock.Raw.narrow (raw_book W p
    (sys W (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C))) har

end LinearTest.Recovery
