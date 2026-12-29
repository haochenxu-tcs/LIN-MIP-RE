import LinearTest.FiberHS
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The nearby eigenvector in P K.3 and E E.3

For S within δ < 1/7 of the projection onto u, the rescaled eigenvector
equation defines a contraction on the closed unit ball about u. This
argument applies to arbitrary bounded operators on complex Hilbert spaces.
-/
noncomputable section

namespace LinearTest.CentralFiber
open scoped InnerProductSpace NNReal

theorem near_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (u : E) (hu : ‖u‖ = 1) (S : E →L[ℂ] E) {δ : ℝ}
    (hd : ‖S - rank u‖ ≤ δ) (hδ : δ < 1/7) :
    ∃ (x : E) (a : ℂ), ⟪u,x⟫_ℂ = 1 ∧ S x = a • x ∧ δ < ‖a‖ ∧ ‖x-u‖ ≤ 7*δ := by
  let D := S - rank u
  let c := fun x => ⟪u,D x⟫_ℂ
  let F := fun x => u + (D x - c x • x)
  let B := Metric.closedBall u 1
  have hp : 0 ≤ δ := (norm_nonneg _).trans hd
  have hx2 (x : E) (hx : x ∈ B) : ‖x‖ ≤ 2 := by
    have h := Metric.mem_closedBall.mp hx
    rw [dist_eq_norm] at h
    linarith only [hu,h,norm_sub_norm_le x u]
  have hD (x : E) : ‖D x‖ ≤ δ * ‖x‖ := D.le_of_opNorm_le hd x
  have hC (x : E) : ‖c x‖ ≤ δ * ‖x‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) u (D x)
    rw [hu,one_mul] at h
    exact h.trans (hD x)
  have hC2 (x : E) (hx : x ∈ B) : ‖c x‖ ≤ 2*δ :=
    (hC x).trans ((mul_le_mul_of_nonneg_left (hx2 x hx) hp).trans_eq (mul_comm _ _))
  have hF (x : E) (hx : x ∈ B) : ‖F x - u‖ ≤ 6 * δ := by
    unfold F
    rw [add_sub_cancel_left]
    apply (norm_sub_le _ _).trans
    rw [norm_smul]
    linarith only [hD x, mul_le_mul_of_nonneg_left (hx2 x hx) hp,
      mul_le_mul (hC2 x hx) (hx2 x hx) (norm_nonneg _) (by positivity)]
  have hB : Set.MapsTo F B B := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    exact (hF x hx).trans (by linarith only [hδ])
  let K : ℝ≥0 := ⟨5 * δ, by positivity⟩
  have hf : ContractingWith K (hB.restrict F B B) := by
    refine ⟨NNReal.coe_lt_one.mp (show 5 * δ < 1 by linarith), lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (F x.val) (F y.val) ≤ 5 * δ * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    have hid : F x.val - F y.val =
        D (x.val - y.val) - (c x.val • (x.val - y.val) + c (x.val - y.val) • y.val) := by
      unfold F c
      rw [map_sub, inner_sub_right, smul_sub, sub_smul]
      abel
    rw [hid]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hD _) (norm_add_le _ _)).trans
    rw [norm_smul, norm_smul]
    linarith only [mul_le_mul_of_nonneg_right (hC2 x.val x.property) (norm_nonneg (x.val-y.val)),
      mul_le_mul (hC (x.val-y.val)) (hx2 y.val y.property) (norm_nonneg _) (by positivity)]
  have huB : u ∈ B := Metric.mem_closedBall_self (by norm_num)
  have hbc : IsComplete B := Metric.isClosed_closedBall.isComplete
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' hbc hB hf huB (edist_ne_top _ _)
  change F x = x at hfix
  let a : ℂ := 1 + c x
  have ha : δ < ‖a‖ := by
    have hh := norm_sub_norm_le (1:ℂ) a
    rw [norm_one, show 1 - a = -c x by unfold a; abel, norm_neg] at hh
    linarith only [hC2 x hx, hh,hδ]
  have he : u + D x = a • x := by
    unfold a
    rw [add_smul,one_smul]
    change u + (D x - c x • x) = x at hfix
    rw [← add_sub_assoc] at hfix
    exact sub_eq_iff_eq_add.mp hfix
  have hn : ⟪u,x⟫_ℂ = 1 := by
    have hh := congrArg (fun y => ⟪u,y⟫_ℂ) he
    dsimp only at hh
    rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at hh
    have hh' : a = a * ⟪u,x⟫_ℂ := by
      simpa only [RCLike.ofReal_one, one_pow] using hh
    exact mul_left_cancel₀ (norm_pos_iff.mp (hp.trans_lt ha)) (hh'.symm.trans (mul_one _).symm)
  refine ⟨x,a,hn,?_,ha, ?_⟩
  · rw [← he]
    unfold D
    rw [ContinuousLinearMap.sub_apply, rank_apply, hn, one_smul]
    abel
  · have h := hF x hx
    rw [hfix] at h
    linarith only [h,hp]

end LinearTest.CentralFiber
