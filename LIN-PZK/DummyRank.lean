import DummyProfile
import DummyPositionBound
import DummyAccess
import IndexedFrame
import Advance.ControlReturns

/-!
## Reusing the packet ranks for the actual indexed queries

The packet plan has zero arithmetic ports. Its points, ranks and patches
supply the geometry, while the actual query words and address labels come
from the input-dependent indexed sampler. The frame extension has the
same repair cost and its action laws use only ground words.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Generate Draw Test BitGame ChartsRecovery Table8 Finset Filter
open scoped Classical Topology BigOperators
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span

variable {p : ℕ} [Fact p.Prime] (w : ℕ → Instance)
    (R : Hon.Relators 8 J (H 8 p J)) (C : Hon.Lift.Laws (directionMap 8 p J))
    {S : ∀ i, ((concrete 0 p shapes R C).pad (book w) i).Points p}
    {η : ℝ} (M : Scheme shapes R C (book w) S η) (L : DummyAddress.Labels M)

abbrev rank (n : ℕ) : IndexedTape.Plan.Geometry
    (pts (w (M.φ n)) (concrete 0 p shapes R C) (S (M.φ n))) where
  I := (M.geo M.wired.some n).I
  X := (M.geo M.wired.some n).X
  B := (M.geo M.wired.some n).B
  mass := (M.D n).wgt
  patch := (M.D n).part
  perm := M.action n
  lab j b := L n j (b.1,some b.2)
  links := (M.geo M.wired.some n).links

theorem rank_valid (n : ℕ) :
    (rank w R C M L n).Valid (min (distance 8 p J η) 1) 2304 := by
  have h := M.valid M.wired.some n
  exact ⟨h.nn,h.prob,h.exp2,h.cov,h.size,h.rel,h.inv,h.dist,h.code,h.signal⟩

abbrev finished (n : ℕ) := (rank w R C M L n).extend (M.transport n)

theorem finished_valid (n : ℕ) :
    (finished w R C M L n).Valid (min (distance 8 p J η) 1) 2304 :=
  (rank w R C M L n).extend_valid (M.transport n) (rank_valid w R C M L n)

theorem repair_limit :
    Tendsto (fun n => (finished w R C M L n).repairError) atTop (𝓝 0) := by
  simp only [finished,IndexedTape.Plan.Geometry.same_repair]
  exact M.repair_limit M.wired.some

theorem position_eq (n : ℕ) (z : (plan (w (M.φ n))).source.Ω)
    (i : Fin ((plan (w (M.φ n))).bit.ar z)) :
    (rank w R C M L n).position (M.transport n) z i =
    let b := (plan (w (M.φ n))).target.name z i
    ∑ j, (M.D n).wgt j * (𝔼 x, DummyAddress.positionCost M L n j (b.1,some b.2)
      ((plan (w (M.φ n))).target.off z i) x) := by
  unfold IndexedTape.Plan.Geometry.position Framing.occurrence
  simp only [shift_eq w R C M n z i]
  rfl

variable (hcol : Scheme.ColorStationaryInternal shapes R C (book w) S)
    (hc : M.TracksColorsInternal) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hfee : ∀ n b, DummyAddress.fee M L n b ≤ e n)
include hcol

include he hfee in
theorem access_limit :
    Tendsto (fun n => (finished w R C M L n).accessError) atTop (𝓝 0) := by
  obtain ⟨b,hb,hpos⟩ := DummyAddress.positions M L IndexedTape.shifts hcol he hfee
  have h (n : ℕ) := (rank w R C M L n).access_bounds (M.transport n)
    (rank_valid w R C M L n) (hpos n).1 (fun z i => by
      rw [position_eq]
      exact (hpos n).2 _ _ (((plan (w (M.φ n))).limited z).2 i))
  refine squeeze_zero (fun n => (h n).1) (fun n => (h n).2) ?_
  simpa only [mul_zero] using hb.const_mul ((Index.width * 101 : ℕ) : ℝ)

include hc

theorem profile_limit (v : W (Ground 8)) :
    Tendsto (fun n => (rank w R C M L n).profile (M.transport n) v) atTop (𝓝 0) :=
  M.profile_limitInternal (Index.width * 101) hcol hc v

theorem paths_limit :
    Tendsto (fun n => (finished w R C M L n).profileErrorMean) atTop (𝓝 0) := by
  have h (n : ℕ) := (rank w R C M L n).profile_bounds (M.transport n) (rank_valid w R C M L n)
  refine squeeze_zero (fun n => (h n).1) (fun n => (h n).2) ?_
  simpa only [sum_const_zero] using tendsto_finset_sum IndexedTape.shifts
    (fun d _ => profile_limit w R C M L hcol hc (Draw.translate d))

theorem profiles_limit :
    Tendsto (fun n => (rank w R C M L n).profiles (M.transport n)) atTop (𝓝 0) := by
  have ht (t : Ground 8) : Tendsto (fun n => ∑ o : Style,
      (rank w R C M L n).profile (M.transport n) (guardWord (layout o) t)) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum univ
      (fun o _ => profile_limit w R C M L hcol hc (guardWord (layout o) t))
  simpa only [sum_const_zero] using tendsto_finset_sum univ (fun t _ => ht t)

end PZK.Input.Index.Dummy
