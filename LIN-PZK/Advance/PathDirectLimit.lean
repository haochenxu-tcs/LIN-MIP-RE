import Advance.PathDirectPosition
import Advance.PathDirectAverage

/-! # Query mean tends to zero along the original subsequence

The finite offset set provides the simultaneous word estimates.
No additional subsequence and no uniform control over individual
sampled addresses is used. -/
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

noncomputable abbrev missedTrace (n : ℕ) (j : Packet.Sorts (M.D n).K) (d : Fin r → ℤ) : ℝ :=
  density {x | ¬M.queryTrace n j d x}

noncomputable abbrev traceMean (n : ℕ) (d : Fin r → ℤ) : ℝ :=
  weighted (M.D n).wgt fun j => M.missedTrace n j d

theorem traceMean_limit (hcol : ColorStationary σ P C B S) (d : Fin r → ℤ) :
    Tendsto (fun n => M.traceMean n d) atTop (𝓝 0) :=
  Cut.trace_limit _ _ _ _ _ _ _ Sum.inl (M.edge hcol) (Draw.translate d)

variable (L : M.Labels) {F : Finset (Fin r → ℤ)}

private theorem indicator_switch {P : Prop} {d d' : Decidable P} {x y z : ℝ}
    (h : x ≤ @ite ℝ P d 1 0 + y + 2*z) :
    x ≤ @ite ℝ P d' 1 0 + y + 2*z := by
  rw [Subsingleton.elim d' d]
  exact h

theorem ranked_bound (n : ℕ) (j : Packet.Sorts (M.D n).K) {t : ℝ} (ht : 0 < t)
    (hF : (M.plan n).Fixed F) (hs : M.TracedSites F n t) :
    (𝔼 z, 𝔼 x, ∑ i, M.positionCost L n j z x i) ≤
    k * ((∑ d ∈ F, M.missedTrace n j d) + (t + rate n + rate n)) +
      2 * (𝔼 z, 𝔼 x, ∑ i, M.indexedSite L n j z x i) := by
  haveI := (M.D n).live j
  haveI : Nonempty (M.plan n).target.Ω :=
    ⟨(fun _ => false,(fun _ => false,fun _ => false))⟩
  exact Framing.shifted_mean F (fun d x => ¬M.queryTrace n j d x) (M.plan n).step
    (fun z i => ChartsRecovery.read (M.action n j) (Draw.translate ((M.plan n).step z i)))
    (M.positionCost L n j) (M.indexedSite L n j) hF
    (fun z x i => indicator_switch (M.position_bound L n j ht hF hs z x i))

theorem query_bound (n : ℕ) {t : ℝ} (ht : 0 < t)
    (hF : (M.plan n).Fixed F) (hs : M.TracedSites F n t) :
    Framing.querySum (M.chart L n) (M.transport n) ≤
      k * ((∑ d ∈ F, M.traceMean n d) + (t + rate n + rate n)) + 2 * M.siteMean L n :=
  Framing.shifted_mixture (M.D n).wgt F
    (p:=fun j => 𝔼 z, 𝔼 x, ∑ i, M.positionCost L n j z x i)
    (q:=fun j => 𝔼 z, 𝔼 x, ∑ i, M.indexedSite L n j z x i)
    (e:=M.missedTrace n) ((M.valid (M.wire L) n).nn) (M.D n).sum
    (fun j => M.ranked_bound L n j ht hF hs)

theorem query_limit (hcol : ColorStationary σ P C B S) (hF : ∀ n, (M.plan n).Fixed F)
    (hsite : Tendsto (M.siteMean L) atTop (𝓝 0)) :
    Tendsto (fun n => Framing.querySum (M.chart L n) (M.transport n)) atTop (𝓝 0) := by
  obtain ⟨t,ht,hl,hs⟩ := M.traced_sites F
  have h₁ := tendsto_finset_sum F (fun d _ => M.traceMean_limit hcol d)
  have h₂ := ((h₁.add ((hl.add rate_limit).add rate_limit)).const_mul (k:ℝ)).add
    (hsite.const_mul 2)
  simp only [sum_const_zero,add_zero,mul_zero] at h₂
  refine squeeze_zero' (Eventually.of_forall fun n =>
    Framing.querySum_nn _ _ (M.valid (M.wire L) n)) ?_ h₂
  filter_upwards [hs] with n hn
  exact M.query_bound L n (ht n) (hF n) hn

end Scheme
end LinearTest.Hon.FiniteImage
