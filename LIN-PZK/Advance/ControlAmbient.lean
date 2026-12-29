import Advance.TransGuards
import Recovery.FrTowerGap

/-! Exchange the finite rank, sampler, slot, guard and point averages in
the ambient commutator error. The last limit permits a different tail
of the sequence for each fixed positive tolerance. -/
noncomputable section
set_option maxHeartbeats 260000
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Draw Draw.Plan
open scoped BigOperators Classical Topology

variable {r k p : ℕ} {O : Type} [Fact p.Prime] {P : Plan r k O} {S : P.Points p}
    (G : Geometry S) (V : O → Shape r)

def watch (j : G.I) (b : P.J × Residue P.m) (w : Test.W (Ground r)) (x : G.X j) : ℝ :=
  let U := Framing.motion S w
  let R := atSite S b
  let D := G.patch j x
  (Character.ham ((U * R) ∘ D.link) ((R * U) ∘ D.link) : ℝ) / D.size

private theorem weighted_slots {I Z B D : Type}
    [Fintype I] [Fintype Z] [Fintype B] [Fintype D]
    (μ : I → ℝ) (a : I → Z → B → D → ℝ) :
    (∑ j, μ j * (𝔼 z, ∑ i, ∑ g, a j z i g)) =
      (𝔼 z, ∑ i, ∑ g, ∑ j, μ j * a j z i g) := by
  simp only [mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun z _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem watch_mean : ambMean G V (watch G) = ambient G V := by
  let a := fun (j : G.I) (z : P.target.Ω) (i : Fin k) (g : Ground r) =>
    𝔼 x, watch G j (P.target.name z i) (guardWord (V (P.ty (P.target.name z i))) g) x
  exact weighted_slots G.mass a

theorem guard_squeeze (f site amb tr : ℕ → ℝ) (R K : ℝ)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hf : ∀ n, 0 ≤ f n)
    (hs : Tendsto site atTop (𝓝 0)) (ha : Tendsto amb atTop (𝓝 0))
    (ht : Tendsto tr atTop (𝓝 0))
    (h : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      f n ≤ K*R*(2*t) + 6*R*site n + 2*amb n + K*tr n) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hf n),?_⟩
  intro ε hε
  let t := ε / (1 + K*R*2)
  have hp : 0 < t := by unfold t; positivity
  have he : K*R*(2*t) < ε := by
    have he' : t * (1 + K*R*2) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he',hp]
  have hm : Tendsto (fun n => K*R*(2*t) + 6*R*site n + 2*amb n + K*tr n)
      atTop (𝓝 (K*R*(2*t))) := by
    simpa only [mul_zero,add_zero] using
      (((tendsto_const_nhds (x:=K*R*(2*t))).add (hs.const_mul (6*R))).add
        (ha.const_mul 2)).add (ht.const_mul K)
  filter_upwards [h t hp,hm.eventually_lt_const he] with n hn hlim
  exact hn.trans_lt hlim

end LinearTest.Framing
