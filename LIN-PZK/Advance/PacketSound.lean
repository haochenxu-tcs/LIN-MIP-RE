import Advance.Frontier
import Advance.PacketAddresses
import Advance.PacketTables
/-! Uniform soundness and extraction on the actual concrete games.
All relations used here are fixed before the input sequence. -/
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


variable {η : ℝ}

theorem readout_common (h2 : (2 : ZMod p) ≠ 0)
    (hi : Center.groundList layout ⊆ R.chart)
    (e : ℕ → ℕ) (A : MatrixData (experiments W p R C Z ∘ e) p)
    (S : ∀ n, (experiments W p R C Z (e n)).Points p) (d : ℕ → ℝ)
    (hs : ((checks W p R C Z).along e).Readout A atTop S d)
    (ho : Observed W p R C Z η e S d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Common ((experiments W p R C Z ∘ e) ∘ φ) layout atTop := by
  have hr := (sampling W p R C Z).reindex (book W) scale e hs
  obtain ⟨M,hm⟩ := deploy_colors (shapes W) (Hon.install Z R) C ((book W).along e)
    S η ho.charts ho.color
  obtain ⟨L,hl⟩ := M.addresses hr
  exact ⟨M.φ,M.strict,packet_tables W p R C Z h2 hi hs ho M hm L hl⟩

theorem sound_gap {δ : ℝ} (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤)
    (hi : Center.groundList layout ⊆ R.chart) :
    GoalGap W p R C Z :=
  control_gap W p R C Z (odd_of_threshold p hp) (extract_players W p R C Z hp hc hz)
    (readout_common W p R C Z (odd_of_threshold p hp) hi)

theorem sequential_witness {δ : ℝ} (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤)
    (hi : Center.groundList layout ⊆ R.chart)
    (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (family W p R C Z (e i)))
    (hl : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Common ((experiments W p R C Z ∘ e) ∘ φ) layout atTop ∧
      ∀ᶠ i in atTop, (∃ z, Certificate W (e (φ i)) z) ∧ halts (e (φ i)) := by
  obtain ⟨ψ,A,S,d,hψ,_,hs,ho⟩ := extract_players W p R C Z hp hc hz e B hl
  obtain ⟨φ,hφ,ht⟩ := readout_common W p R C Z (odd_of_threshold p hp) hi _ A S d hs ho
  exact ⟨ψ ∘ φ,hψ.comp hφ,ht,control_decoded W p R C Z (e ∘ ψ) φ ht⟩

end LinearTest.Recovery
