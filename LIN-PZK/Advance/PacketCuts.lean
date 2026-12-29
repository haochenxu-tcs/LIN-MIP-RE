import Advance.PacketMiss
import Advance.ControlAmbient
/-! Guard labels agree in weighted mean under the actual address law. -/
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

open BitGame.ExternalPorts
variable (L : M.Labels)

variable [Fintype O] (V : O → Shape r)

theorem cuts_limit (hcol : ColorStationary σ P C B S)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hgap : ∀ i, Framing.Tower.GapBound (S i) V (b i))
    (hsite : Tendsto (M.siteMean L) atTop (𝓝 0)) :
    Tendsto (fun n => Framing.labelCuts (M.chart L n) (M.transport n) V) atTop (𝓝 0) := by
  have hv := M.valid (M.wire L)
  have ha : Tendsto (fun n => Framing.ambMean (M.chart L n) V
      (Framing.watch (M.chart L n))) atTop (𝓝 0) := by
    simp only [Framing.watch_mean]
    exact Framing.Tower.result (hb.comp M.strict.tendsto_atTop)
      (fun n => hgap (M.φ n)) (M.chart L) (by norm_num : (0:ℝ) ≤ 2304) hv
  let T := fun n o g => Framing.traceCost (M.chart L n) (M.follows n) (guardWord (V o) g)
  have hu (o : O) : Tendsto (fun n => ∑ g, T n o g) atTop (𝓝 0) := by
    have he (g : Ground r) : Tendsto (fun n => T n o g) atTop (𝓝 0) :=
      M.trace_limit hcol (guardWord (V o) g)
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun g _ => he g)
  have ht : Tendsto (fun n => ∑ o, ∑ g, T n o g) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun o _ => hu o)
  refine Framing.guard_squeeze _ _ _ _ (Fintype.card (Ground r)) k (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (fun n => Framing.labelCuts_nn _ _ V (hv n)) hsite ha ht ?_
  intro t hp
  have he : ∀ᶠ n in atTop, ∀ o g, ∀ j b x,
      Framing.guardMiss (M.action n j) (M.transport n j) (L n j) b (guardWord (V o) g) x ≤
      2 * (t + 2 * M.site L n j b (read (M.action n j) (guardWord (V o) g) x) +
          M.site L n j b x + M.commCost n j b (guardWord (V o) g) x) +
        (if ¬ M.follows n j (guardWord (V o) g) x then 1 else 0) :=
    eventually_all.mpr fun o => eventually_all.mpr fun g => M.miss_le L _ hp
  filter_upwards [he] with n hn
  exact Framing.labelCuts_bound (M.chart L n) (M.transport n) V (M.site L n)
    (Framing.watch (M.chart L n)) (M.follows n) (t:=t) (hv n)
    (fun j b g x => hn ((M.plan n).ty b) g j b x)

end Scheme
end LinearTest.Hon.FiniteImage
