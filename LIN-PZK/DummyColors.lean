import DummyRestore
import DummyWalk

/-!
# Stationarity on the internal motion alphabet
Each required singleton color mask is present on a fixed positive fraction
of the structural tape. The statement follows the same subsequence as the
structural readout and the arithmetic tests.
-/

noncomputable section
open scoped Classical Topology BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000

namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.ChartsRecovery LinearTest.Draw LinearTest.Test
  LinearTest.Hon.Generate LinearTest.Hon.FiniteImage ExpanderMass Finset Filter
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span concrete directionMap

private theorem single_eq {p : ℕ} [Fact p.Prime] {A X : Type} [Fintype A] [DecidableEq A]
    {r : A → ℕ} (V : X → Equiv.Perm (Atom.Pt r)) (f : A → ZMod p) (x : X) :
    colorLoss V f (Hon.single x) =
      density {y | Atom.liftColor r f (V x y) ≠ Atom.liftColor r f y} := by
  rw [colorLoss,Hon.eval_single]
  unfold density
  congr 2
  apply congrArg Finset.card
  ext y
  simp only [mem_filter,mem_univ,true_and,mem_points,Set.mem_setOf_eq]

variable {p : ℕ} [Fact p.Prime]
    (σ : J → Shape 8) (P : Hon.Relators 8 J (H 8 p J))
    (C : Hon.Lift.Laws (directionMap 8 p J))
    (w : ℕ → Instance)
    (S : ∀ i, ((concrete 0 p σ P C).pad (book w) i).Points p)

theorem colors (h₂ : (2 : ZMod p) ≠ 0)
    (h : Tendsto (fun i => fixedLoss (concrete 0 p σ P C) (w i) (S i)) atTop (𝓝 0)) :
    Scheme.ColorStationaryInternal σ P C (book w) S := by
  intro z
  apply Tendsto.congr' _ (color_limit (concrete 0 p σ P C) w S h₂ h z)
  exact Eventually.of_forall fun i => single_eq (S i).native (S i).f (Hon.chartName z)

end PZK.Input.Index.Dummy
