import Recovery.TDrop
import Recovery.TTriple

/-! # A bound on the total energy, uniform in the degree -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade.Lines
open RelativeT Finset
open scoped InnerProductSpace

variable {G R E : Type} [Group G] [Ring R] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (π : G →* E ≃ₗᵢ[ℂ] E) (L : Lines G R m)

variable [CompleteSpace E]

def mass (x : E) (n : ℕ) := ‖layer (L.S π n) (L.S π (n+1)) x‖^2

theorem step (x : E) (hp : π L.p x = x) (hq : π L.q x = x) (n : ℕ) :
    3 * L.mass π x (n+1) ≤ 2 * L.mass π x n +
      24 * ∑ i, L.mass π (x-π (L.s i) x) (n+1) := by
  have h₁ := L.one_third π n x hp hq
  have h₂ := L.one_third π (n+1) x hp hq
  have h₃ := pile (layer (L.U π n) (L.S π (n+1)) x) (fun i => L.moved π n i x)
    (fun i => L.mass π (x-π (L.s i) x) (n+1)) (L.moved_error π n x) (L.moved_pair π n x)
  rw [L.moved_energy] at h₃
  have h₄ := layer_energy (L.SU π (n+1)) x
  have h₅ := layer_energy (L.SS π (n+1)) x
  change 3 * ‖layer (L.S π (n+1)) (L.S π (n+2)) x‖^2 ≤
    2 * ‖layer (L.S π n) (L.S π (n+1)) x‖^2 + _
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem total (x : E) (n : ℕ) : ∑ k ∈ range n, L.mass π x k =
    ‖x - proj (L.S π n) x‖^2 := by
  have h := telescopes (L.S π) (L.SS π) x n
  have hx : x ∈ L.S π 0 := (L.memS π).mpr (by simp)
  rw [proj_self _ hx] at h
  exact h.trans (by linarith only [proj_norm_sq (L.S π n) x])

theorem partial_sum (x : E) (n : ℕ) :
    ∑ k ∈ range n, L.mass π x (k+1) ≤ ‖x‖^2 := by
  have h := L.total π x (n+1)
  rw [sum_range_succ'] at h
  have h' : 0 ≤ L.mass π x 0 := sq_nonneg _
  linarith only [h,h',proj_norm_sq (L.S π (n+1)) x,sq_nonneg ‖proj (L.S π (n+1)) x‖]

theorem mass_bound (x : E) (hp : π L.p x = x) (hq : π L.q x = x)
    (ha : π (L.A (L.u [])) x = x) (hb : π (L.B (L.u [])) x = x) (n : ℕ) :
    ‖x - proj (L.S π n) x‖^2 ≤ 24 * ∑ i, ‖x-π (L.s i) x‖^2 := by
  have h₀ : L.mass π x 0 = 0 := by
    have hx : x ∈ L.S π 1 := (L.memS π).mpr (by
      intro l hl
      have h : l = [] := List.length_eq_zero_iff.mp (by omega)
      rw [h]
      exact ⟨ha,hb⟩)
    rw [mass,layer,proj_self _ hx,proj_self _ (L.SS π 0 hx),sub_self,norm_zero]
    norm_num
  have hh := sum_le_sum (s := range n) (fun k _ => L.step π x hp hq k)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_comm (s := range n) (t := univ)] at hh
  have h := sum_le_sum (s := univ) (fun i _ => L.partial_sum π (x-π (L.s i) x) n)
  have h' := sum_range_succ' (L.mass π x) n
  rw [sum_range_succ,h₀,add_zero] at h'
  have hn : 0 ≤ L.mass π x n := sq_nonneg _
  rw [← L.total π x n]
  linarith only [hh,h,h',hn]

end LinearTest.Kazhdan.Upgrade.Lines
