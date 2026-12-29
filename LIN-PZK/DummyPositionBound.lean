import DummyPosition
import DummyWalk

/-!
# Uniform bound over all shifts and names

The error goes to zero on the full chosen subsequence. Within the
exceptional finite prefix every normalized position cost is at most one.
-/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace PZK.DummyAddress

open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open Expand.Stage BitGame.ExternalPorts
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme σ P C B S η) (L : Labels M)

theorem positions (F : Finset (Fin r → ℤ))
    (hcol : Scheme.ColorStationaryInternal σ P C B S)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hfee : ∀ n b, fee M L n b ≤ e n) :
    ∃ e' : ℕ → ℝ, Tendsto e' atTop (𝓝 0) ∧ ∀ n, 0 ≤ e' n ∧
      ∀ b d, d ∈ F →
        (∑ j, (M.D n).wgt j * (𝔼 x, positionCost M L n j b d x)) ≤ e' n := by
  obtain ⟨t,ht,hl,hs⟩ := M.traced_sites F
  have htr (d : Fin r → ℤ) : Tendsto (fun n => M.traceMean n d) atTop (𝓝 0) :=
    M.trace_limitInternal hcol (Draw.translate d)
  have h₁ := tendsto_finset_sum F (fun d _ => htr d)
  have h₂ := ((h₁.add ((hl.add rate_limit).add rate_limit)).add (he.const_mul 2)).abs
  simp only [sum_const_zero,add_zero,mul_zero,abs_zero] at h₂
  let u (n : ℕ) := |(∑ i ∈ F, M.traceMean n i) + (t n + rate n + rate n) + 2 * e n|
  refine ⟨fun n => if M.TracedSites F n (t n) then u n else 1,?_,?_⟩
  · refine (show Tendsto u atTop (𝓝 0) from h₂).congr' ?_
    filter_upwards [hs] with n hn
    exact (if_pos hn).symm
  · intro n
    dsimp only
    split
    next hn =>
      refine ⟨abs_nonneg _,fun b d hd => ?_⟩
      refine (position_mean M L n (ht n) hn b d hd).trans (le_trans ?_ (le_abs_self _))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hfee n b) (by norm_num))
    next => exact ⟨zero_le_one,fun b d _ => position_one M L n b d⟩

end PZK.DummyAddress
