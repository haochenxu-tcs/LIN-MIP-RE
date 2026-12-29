import Advance.BackShift
/-! Uniformity for all labels of the growing groups, evaluated through
the links to the old cell. The exceptional set may depend on the label. -/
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

variable (g : ∀ n, Fin (S n).size → ZMod p)
include hv ht in
theorem shifts_all {t : ℝ} (ht' : 0 < t) :
    ∀ᶠ n in atTop, ∀ b : (M (n+k)).A,
      (Character.ham ((M (n+k)).V b ∘ D.view S n)
        (D.view S n ∘ (S n).τ b):ℝ) / (S n).size ≤ t := by
  let H := fun n (b : (M (n+k)).A) =>
    (Character.ham ((M (n+k)).V b ∘ D.view S n)
      (D.view S n ∘ (S n).τ b):ℝ) / (S n).size
  choose a _ ha using fun n => exists_max_image univ (H n) univ_nonempty
  let v : ∀ n, X (n+k) → X (n+k) := fun _ => id
  have hd : Tendsto (fun n => H n (a n)) atTop (𝓝 0) := by
    apply D.shift_limit S hv ht v (fun _ => 0)
      (fun n => ⇑((M (n+k)).V (a n))) a
    refine squeeze_zero (fun _ => density_nonneg _) (fun n => Decomp.mono ?_) (D.marks a)
    rintro x h ⟨hx,he⟩
    exact h ⟨hx,_,rfl,he⟩
  filter_upwards [hd.eventually_lt_const ht'] with n hn b
  exact (ha n b (mem_univ _)).trans hn.le

end Ready
end LinearTest.Expand
