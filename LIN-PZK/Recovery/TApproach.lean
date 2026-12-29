import Recovery.TEnergy
import Recovery.TWords

/-! # Vanishing of the distance to the root-invariant spaces -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade.Lines
open RelativeT Finset
open scoped InnerProductSpace

variable {G R E : Type} [Group G] [Ring R] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (π : G →* E ≃ₗᵢ[ℂ] E) (L : Lines G R m)

open Filter
open scoped Topology
variable [CompleteSpace E]

theorem both_bound (h : AddSubgroup.closure (Set.range L.u) = ⊤)
    (x : E) (hp : π L.p x = x) (hq : π L.q x = x)
    (ha : π (L.A (L.u [])) x = x) (hb : π (L.B (L.u [])) x = x) :
    ‖x-proj (F π (both L.A L.B)) x‖ ≤
      2 * (2 * Real.sqrt (24 * ∑ i, ‖x-π (L.s i) x‖^2)) := by
  have hr (r : R) : δ π (L.A r) x ≤ 2 * Real.sqrt (24 * ∑ i, ‖x-π (L.s i) x‖^2) ∧
      δ π (L.B r) x ≤ 2 * Real.sqrt (24 * ∑ i, ‖x-π (L.s i) x‖^2) := by
    obtain ⟨n,hn⟩ := L.bounded π h r
    have hs := L.mass_bound π x hp hq ha hb n
    have ht := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (norm_nonneg _)] at ht
    obtain ⟨u,v⟩ := hn _ (proj_mem _ x)
    exact ⟨(δ_near π _ _ _ u).trans (mul_le_mul_of_nonneg_left ht (by norm_num)),
      (δ_near π _ _ _ v).trans (mul_le_mul_of_nonneg_left ht (by norm_num))⟩
  exact both_near π L.roots x _ (fun r => (hr r).1) (fun r => (hr r).2)

theorem approach (h : AddSubgroup.closure (Set.range L.u) = ⊤)
    (x : ℕ → E) (hp : ∀ n, π L.p (x n) = x n) (hq : ∀ n, π L.q (x n) = x n)
    (ha : ∀ n, π (L.A (L.u [])) (x n) = x n) (hb : ∀ n, π (L.B (L.u [])) (x n) = x n)
    (hx : ∀ g, Tendsto (fun n => ‖π g (x n)-x n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n-proj (F π (both L.A L.B)) (x n)‖) atTop (𝓝 0) := by
  have h₁ (i : Fin m) : Tendsto (fun n => ‖x n-π (L.s i) (x n)‖^2) atTop (𝓝 0) := by
    simpa only [norm_sub_rev (π (L.s i) _) _,zero_pow (by decide : 2 ≠ 0)] using
      (hx (L.s i)).pow 2
  have h₂ : Tendsto (fun n => 24 * ∑ i, ‖x n-π (L.s i) (x n)‖^2) atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum univ (fun i _ => h₁ i)).const_mul 24
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    L.both_bound π h (x n) (hp n) (hq n) (ha n) (hb n)) ?_
  simpa using (h₂.sqrt.const_mul 2).const_mul 2

end LinearTest.Kazhdan.Upgrade.Lines
