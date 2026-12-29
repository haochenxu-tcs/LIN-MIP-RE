import Recovery.Failure
import Recovery.Bundle

/-! Remaining geometry after evaluating the ambient commutator costs at
the actual structural tests. No rank hypothesis is used for these costs
apart from domination of the mixture and positivity of the weights. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
set_option synthInstance.maxSize 4096
open Draw Draw.Plan Draw.Plan.Presentation Filter Table8 Finset Framing ChartsRecovery
open Test Words BitGame BitGame.ExternalPorts Hon
open scoped Classical Topology Matrix
set_option maxHeartbeats 340000

variable {r k : ℕ} {O : Type}
theorem generic_guards {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (B : Hon.Family r k O J)
    (V : O → Shape r) (σ : J → Shape r) (hσ : ∀ i j t, V ((B.plan i).ty (B.e i j,t)) = σ j)
    {H : Type} [Fintype H] (A : Hon.System r k J H) (ℓ : ℕ)
    (ha : A.ExternalSplit)
    (hw : ∀ j t, A.Has (.raw (commuteWord (rename chartName (guardWord (σ j) t)) (bitName j)))) :
    UniformGuards (A.presentation B ℓ) V p := by
  intro e M l S d hs
  have hS := A.reindex B ℓ e hs
  have hv := Framing.computed A (B.along e) ℓ hS ha
    V σ (fun i j t => hσ (e i) j t) hw
  exact hv

variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

theorem all_guards :
    UniformGuards (checks W p R C Z) layout p :=
  generic_guards (book W) layout (shapes W) (fun _ _ _ => rfl)
    (Hon.Generate.concrete _ p (shapes W) (Hon.install Z R) C) scale
    (Hon.Generate.concrete_split (shapes W) (Hon.install Z R) C)
    (fun j t => has_guard (shapes W) (Hon.install Z R) C j t)

def Obstruction : Prop :=
  letI : Fintype (checks W p R C Z).K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  Failure (checks W p R C Z) layout p

theorem alternative (h2 : (2 : ZMod p) ≠ 0)
    (hz : RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤) :
    (∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s) ∨
      Obstruction W p R C Z := by
  letI : Fintype (checks W p R C Z).K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  let A := sys W (Dir W p) (Hon.install Z R) (Hon.Generate.required 8 p (Keys W) ∪ C)
  exact gap_or_failure W (fun _ => A.time) (Hon.Aux 8 (Keys W) (Labels W p))
    (checks W p R C Z) h2 (A.le_span scale) (reads_relations W p R C Z) hz (all_guards W p R C Z)

end LinearTest.Recovery
