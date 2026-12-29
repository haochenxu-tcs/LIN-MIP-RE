import Recovery.HonAlong
import Recovery.ConcreteNames
import Recovery.FrComputed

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
set_option maxHeartbeats 180000

variable {r k L : ℕ} {O : Type} {P : ℕ → Plan r k O}
def Charts (D : Presentation P L) (V : O → Shape r) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p), (D.along e).small R →
    ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
    ∀ (S : ∀ i, (P (e i)).Points p) (d : ℕ → ℝ),
      (D.along e).Readout R (U : Filter ℕ) S d →
      BudgetAt (P ∘ e) V S (U : Filter ℕ)

theorem generic_measured {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (B : Hon.Family r k O J)
    (V : O → Shape r) (σ : J → Shape r) (hσ : ∀ i j t, V ((B.plan i).ty (B.e i j,t)) = σ j)
    {H : Type} [Fintype H] (A : Hon.System r k J H) (ℓ : ℕ)
    (ha : A.ExternalSplit)
    (hw : ∀ j t, A.Has (.raw (commuteWord (rename chartName (guardWord (σ j) t)) (bitName j)))) :
    Charts (A.presentation B ℓ) V p → Local (A.presentation B ℓ) V p := by
  intro h e M hm U hu S d hs
  have hS := A.reindex B ℓ e hs
  have hv := Framing.computed A (B.along e) ℓ hS ha
    V σ (fun i j t => hσ (e i) j t) hw
  exact hv.elim fun b hb => combine (D := (A.presentation B ℓ).along e) (M := M) (S := S) (b := b) (h e M hm U hu S d hs) hs hb.1 hb.2.1 hb.2.2

variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

theorem measured (h : Charts (checks W p R C Z) layout p) :
    Local (checks W p R C Z) layout p :=
  generic_measured (book W) layout (shapes W) (fun _ _ _ => rfl)
    (Hon.Generate.concrete _ p (shapes W) (Hon.install Z R) C) scale
    (Hon.Generate.concrete_split (shapes W) (Hon.install Z R) C)
    (fun j t => has_guard (shapes W) (Hon.install Z R) C j t) h

end LinearTest.Recovery
