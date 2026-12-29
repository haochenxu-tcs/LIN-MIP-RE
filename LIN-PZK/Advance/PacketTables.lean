import Advance.PacketGeometry
import Advance.ControlGap
/-! Recover tables on a subsequence of the original periods. No
power of a point assignment and no change to its sampling law. -/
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


variable {η : ℝ} {e : ℕ → ℕ} {A : MatrixData (experiments W p R C Z ∘ e) p}
    {S : ∀ n, (experiments W p R C Z (e n)).Points p} {d : ℕ → ℝ}

theorem packet_tables (h2 : (2 : ZMod p) ≠ 0)
    (hi : Center.groundList layout ⊆ R.chart)
    (hs : ((checks W p R C Z).along e).Readout A atTop S d)
    (ho : Observed W p R C Z η e S d)
    (M : Scheme (shapes W) (Hon.install Z R) C ((book W).along e) S η)
    (hm : M.TracksColors) (L : M.Labels) (hl : Tendsto (M.siteMean L) atTop (𝓝 0)) :
    Common ((experiments W p R C Z ∘ e) ∘ M.φ) layout atTop := by
  have hr := (sampling W p R C Z).reindex (book W) scale e hs
  have hf (i) : (M.plan i).Fixed (univ.image Table8.move) :=
    sampler_steps W.H (e (M.φ i)) (sampling W p R C Z).time
      (Hon.Aux 8 (Keys W) (Labels W p))
  obtain ⟨b,_,hb,hg⟩ := ho.guards
  have hy := M.fits L layout hr hi hf ho.color hm hb hg hl
  exact control_common W p R C Z (e:=e) hs M.φ M.strict (M.finished L) h2
    M.dist_pos (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2304) hy

end LinearTest.Recovery
