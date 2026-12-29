import Advance.BackShift
/-! Return the corrected field to the original sampled field. -/
noncomputable section
namespace LinearTest.Expand
open PanelRepair Filter Finset ExpanderMass Pruning Equiv Repair BitGame
open scoped BigOperators Topology Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
open LinearTest.Repair (ind ind_mem)
namespace Ready
variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {ε : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (ε i)} {h : ℝ} {k : ℕ}
    (D : Ready M h k) {p : ℕ} [Fact p.Prime]
    (S : ∀ n, Slice ↥(D.Y n) (M (n+k)).A p)
    {c : ℝ} (hv : ∀ n, (S n).Valid (D.act n) c)
    (ht : Tendsto (fun n => (S n).retained) atTop (𝓝 1))
variable {Ω : ℕ → Type} (v : ∀ n, X (n+k) → Ω n)
    (g : ∀ n, Fin (S n).size → ZMod p)

include hv ht in
theorem repair_limit (F : ∀ n, D.Z n → ZMod p) (f : ∀ n, Ω n → ZMod p)
    (he : ∀ n x, F n (D.e n x) = f n (v n x))
    (hr : Tendsto (fun n => repair ((S n).decode (D.z n) (g n)) (F n)) atTop (𝓝 0)) :
    Tendsto (fun n => repair (D.chart S v g n) (f n)) atTop (𝓝 0) := by
  let E := fun n => {z : D.Z n | f n (v n (back (D.e n) z)) ≠ F n z}
  have hE : Tendsto (fun n => density ((D.e n) ⁻¹' E n)) atTop (𝓝 0) := by
    have h0 (n) : (D.e n) ⁻¹' E n = ∅ := by ext; simp [E,back_inv,he]
    simp only [h0]
    simp [density,points]
  have ht' := (D.small_event S hv ht E hE).add hr
  rw [zero_add] at ht'
  refine squeeze_zero (fun n => by unfold repair; positivity) (fun n => ?_) ht'
  unfold repair
  rw [LinearTest.Repair.Cover.ham_avg, LinearTest.Repair.Cover.ham_avg]
  let a := fun i => f n (v n (D.toOld n ((S n).link i)))
  let b := fun i => F n (D.z n ((S n).link i))
  change (𝔼 i, ind (a i ≠ g n i)) ≤ (𝔼 i, ind (a i ≠ b i)) + (𝔼 i, ind (b i ≠ g n i))
  rw [← expect_add_distrib]
  refine expect_le_expect (fun i _ => ?_)
  let a := f n (v n (D.toOld n ((S n).link i)))
  let b := F n (D.z n ((S n).link i))
  change ind (a ≠ g n i) ≤ ind (a ≠ b) + ind (b ≠ g n i)
  by_cases hab : a = b
  · rw [hab]
    exact le_add_of_nonneg_left (ind_mem _).1
  · exact (ind_mem _).2.trans (by
      rw [ind, if_pos hab]
      exact le_add_of_nonneg_right (ind_mem _).1)

end Ready
end LinearTest.Expand
