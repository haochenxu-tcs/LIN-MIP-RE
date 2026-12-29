import Advance.PacketAgree
import Advance.PacketTrace
import Advance.TransStationary
import Advance.PathDirectCosts
/-! Every fixed control word preserves all masks on every traced path,
eventually. Averaging now only costs the probability of losing a trace. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

namespace Scheme
open Expand.Stage
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme σ P C B S η)


theorem masks (hc : M.TracksColors) (w : W (Ground r)) :
    ∀ᶠ n in atTop, ∀ j x, M.follows n j w x →
      Framing.sameProfile k ((M.D n).part j) (M.action n j) (M.transport n j) w x := by
  obtain ⟨t,ht,hd⟩ := maskCost_threshold (k:=k) rate_limit
    (fun i => by unfold rate; positivity) (survey_distance σ P C B S M.T M.surv)
  have hφ := M.strict.tendsto_atTop
  let v := Test.rename (Sum.inl : Ground r → Controls r) w
  filter_upwards [hd,M.frames w,hφ.eventually (M.N.theta_iso v),
    hφ.eventually (M.N.tests v (field σ P C B S) (hc v) ht)] with n h₀ h₁ h₂ h₃ j x hx
  unfold Framing.sameProfile
  rw [h₁ j x hx]
  exact M.local_agree n j (read (M.action n j) w x) x v h₀
    (h₂ _ _ hx.chain) (h₃ _ _ hx.chain)

theorem profile_limit (L : M.Labels) (hcol : ColorStationary σ P C B S) (hc : M.TracksColors)
    (w : W (Ground r)) :
    Tendsto (fun n => Framing.profileCost (M.chart L n) (M.transport n) w) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => Framing.profileCost_nn _ _
    (M.valid (M.wire L) n) w) ?_ (M.trace_limit hcol w)
  filter_upwards [M.masks hc w] with n hn
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ((M.valid (M.wire L) n).nn j)
  exact Decomp.mono fun x h hx => h (hn j x hx)

end Scheme
end LinearTest.Hon.FiniteImage
