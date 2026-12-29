import Advance.BackMap
/-! Absolute pointwise coverage on the original cell, and the transfer of
negligible event sequences without dependence on the cell size. -/
noncomputable section
namespace LinearTest.Expand
open PanelRepair Filter Finset ExpanderMass Pruning Equiv Repair BitGame
open scoped BigOperators Topology Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
namespace Ready
variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {ε : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (ε i)} {h : ℝ} {k : ℕ}
    (D : Ready M h k) {p : ℕ} [Fact p.Prime]
    (S : ∀ n, Slice ↥(D.Y n) (M (n+k)).A p)
    {c : ℝ} (hv : ∀ n, (S n).Valid (D.act n) c)
    (ht : Tendsto (fun n => (S n).retained) atTop (𝓝 1))

def view (n : ℕ) := D.toOld n ∘ (S n).link

include hv ht in
theorem coverage {Ω : ℕ → Type} (v : ∀ n, X (n+k) ↪ Ω n) :
    ∀ᶠ n in atTop, ∀ w : Ω n,
      (𝔼 i, if v n (D.view S n i) = w then (1:ℝ) else 0) ≤
        8 / (Fintype.card (X (n+k)):ℝ) := by
  filter_upwards [D.large,ht.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)]
    with n hn hh w
  haveI : Nonempty ↥(D.Y n) := (D.ne n).to_subtype
  let f := fun y => if v n (D.toOld n y) = w then (1:ℝ) else 0
  have hf (y) : 0 ≤ f y := by unfold f; split <;> norm_num
  have hb : (𝔼 y, f y) ≤ 2 / Fintype.card ↥(D.Y n) := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (back_count _ _ hn.1 (v n) w) (by positivity)
  have hc : 2 / (Fintype.card ↥(D.Y n):ℝ) ≤ 4 / Fintype.card (X (n+k)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hn.2]
  have hx := ((hv n).upper f hf).trans (hb.trans hc)
  have he := mul_le_mul_of_nonneg_right hh.le (show 0 ≤ 𝔼 i, f ((S n).link i) from
    expect_nonneg (fun _ _ => hf _))
  change (𝔼 i, f ((S n).link i)) ≤ _
  rw [show (8:ℝ) / Fintype.card (X (n+k)) = 2 * (4 / Fintype.card (X (n+k))) by ring]
  linarith

include hv ht in
theorem small_event (E : ∀ n, Set (D.Z n))
    (he : Tendsto (fun n => density ((D.e n) ⁻¹' E n)) atTop (𝓝 0)) :
    Tendsto (fun n => 𝔼 i, LinearTest.Repair.ind (D.z n ((S n).link i) ∈ E n)) atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (D.Z n) := fun n => ⟨(D.ne n).choose⟩
  haveI : ∀ n, Nonempty ↥(D.Y n) := fun n => (D.ne n).to_subtype
  have hy := D.subRange.restrict (s := E) (D.fullRange.small (s := E) he)
  have hd := hy.const_mul 2
  rw [mul_zero] at hd
  refine squeeze_zero' (Eventually.of_forall fun n => expect_nonneg fun _ _ => (LinearTest.Repair.ind_mem _).1) ?_ hd
  filter_upwards [ht.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)] with n hn
  let f := fun y => LinearTest.Repair.ind (D.z n y ∈ E n)
  have hx := (hv n).upper f (fun _ => (LinearTest.Repair.ind_mem _).1)
  have he' := mul_le_mul_of_nonneg_right hn.le (show 0 ≤ 𝔼 i, f ((S n).link i) from
    expect_nonneg (fun _ _ => (LinearTest.Repair.ind_mem _).1))
  change (𝔼 i, f ((S n).link i)) ≤ 2 * density ((D.z n) ⁻¹' E n)
  rw [← Corners.ChamberSlots.avg_ind]
  change (𝔼 i, f ((S n).link i)) ≤ 2 * 𝔼 y, f y
  linarith

end Ready
end LinearTest.Expand
