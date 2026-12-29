import Advance.Frontier
import Advance.PacketPlan
import Advance.PacketColors
/-! Simultaneous extraction along an ordinary subsequence of *any*
near-perfect sequence for the concrete parity games. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8
open Hon.Generate Hon.FiniteImage Internal
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option Elab.async false
variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)
abbrev sampling := concrete (arity W.H) p (shapes W) (Hon.install Z R) C
abbrev experiments := (sampling W p R C Z).pad (book W)

theorem positive_arity : 1 ≤ arity W.H := by
  letI : Nonempty (PlanCell (Token W.H) Move) :=
    ⟨.inl (.inr false,.scalar),none,.zero,.zero⟩
  exact Nat.mul_pos Fintype.card_pos (by decide)

structure Observed (η : ℝ) (e : ℕ → ℕ)
    (S : ∀ n, (experiments W p R C Z (e n)).Points p) (d : ℕ → ℝ) : Prop where
  data : PointData ((checks W p R C Z).along e) p S d
  color : ColorStationary (shapes W) (Hon.install Z R) C ((book W).along e) S
  guards : ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Tendsto b atTop (𝓝 0) ∧
    ∀ n, Framing.Tower.GapBound (S n) layout (b n)
  charts : Deployed (shapes W) (Hon.install Z R) C ((book W).along e) S η

theorem observe {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) {e : ℕ → ℕ}
    {M : MatrixData (experiments W p R C Z ∘ e) p}
    {S : ∀ n, (experiments W p R C Z (e n)).Points p} {d : ℕ → ℝ}
    (hs : ((checks W p R C Z).along e).Readout M atTop S d) :
    Observed W p R C Z η e S d := by
  have hS := (sampling W p R C Z).reindex (book W) scale e hs
  exact ⟨points_of_readout _ (anchor_along _ (actual_anchor W p R C Z) e) hs,
    colors (shapes W) (Hon.install Z R) C ((book W).along e) S hS (positive_arity W)
      (odd_of_threshold p hp),
    all_guards W p R C Z e M atTop S d hs,
    deploy (shapes W) (Hon.install Z R) C ((book W).along e) S η hS hc hp⟩

def Extraction (η : ℝ) : Prop :=
  ∀ (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (family W p R C Z (e i))),
    Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (M : MatrixData (experiments W p R C Z ∘ (e ∘ φ)) p)
      (S : ∀ n, (experiments W p R C Z (e (φ n))).Points p) (d : ℕ → ℝ),
      StrictMono φ ∧ ((checks W p R C Z).along (e ∘ φ)).small M ∧
      ((checks W p R C Z).along (e ∘ φ)).Readout M atTop S d ∧
      Observed W p R C Z η (e ∘ φ) S d

theorem extract_players {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤) :
    Extraction W p R C Z η := by
  intro e B hs
  obtain ⟨M,S,d,φ,hm,hφ,hread,_,_⟩ := from_players W p R C Z hp hc hz e B hs
  refine ⟨φ,fun n => M (φ n), fun n => S (φ n), d ∘ φ,hφ,?_,hread,
    observe W p R C Z hp hc (e:=e ∘ φ) hread⟩
  unfold small at hm
  exact hm.comp hφ.tendsto_atTop

end LinearTest.Recovery
