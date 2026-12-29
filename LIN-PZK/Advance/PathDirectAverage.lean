import Advance.PathDirectQueries

/-! # Joint marginal accounting after permuting each occurrence separately

At each fixed query, pull the error of its occurrence back along that
occurrence's chart permutation. There is no change to the law of the
query and no independence hypothesis. The exceptional mass is summed
over the fixed offset set, not over the growing address alphabet. -/
noncomputable section
set_option maxHeartbeats 220000
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Draw Draw.Plan ExpanderMass
open scoped BigOperators Classical Topology

section
variable {Q Ω Z : Type} [Fintype Q] [Nonempty Q] [Fintype Ω] [Nonempty Ω]
    {k : ℕ} {s : ℝ} (D : Finset Z) (bad : Z → Q → Prop)
    (o : Ω → Fin k → Z) (u : Ω → Fin k → Perm Q)
    (p q : Ω → Q → Fin k → ℝ)

omit [Fintype Ω] [Nonempty Ω] in
theorem shifted_cost (ho : ∀ z i, o z i ∈ D)
    (hp : ∀ z x i, p z x i ≤
      (if bad (o z i) x then (1:ℝ) else 0) + s + 2*q z (u z i x) i) (z : Ω) (i : Fin k) :
    (𝔼 x, p z x i) ≤ (∑ d ∈ D, density {x | bad d x}) + s + 2*(𝔼 x, q z x i) := by
  apply le_trans (expect_le_expect (s:=univ) fun x _ => hp z x i)
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← mul_expect,
    Fintype.expect_equiv (u z i) (fun x => q z (u z i x) i) (fun x => q z x i) (fun _ => rfl)]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← dens]
  exact single_le_sum (f:=fun d => density {x | bad d x})
    (fun _ _ => density_nonneg _) (ho z i)

theorem shifted_mean (ho : ∀ z i, o z i ∈ D)
    (hp : ∀ z x i, p z x i ≤
      (if bad (o z i) x then (1:ℝ) else 0) + s + 2*q z (u z i x) i) :
    (𝔼 z, 𝔼 x, ∑ i, p z x i) ≤
      k*((∑ d ∈ D, density {x | bad d x}) + s) + 2*(𝔼 z, 𝔼 x, ∑ i, q z x i) := by
  have h (z : Ω) := sum_le_sum (s:=univ) fun i _ => shifted_cost D bad o u p q ho hp z i
  have ht := expect_le_expect (s:=univ) fun z _ => h z
  rw [mul_add]
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
    expect_add_distrib,← mul_expect,Fintype.expect_const,← expect_sum_comm] using ht

end

section
variable {I Z : Type} [Fintype I] (μ : I → ℝ) (D : Finset Z)
    {s : ℝ} {k : ℕ} {p q : I → ℝ} {e : I → Z → ℝ}

theorem shifted_mixture (hμ : ∀ i, 0 ≤ μ i) (hu : ∑ i, μ i = 1)
    (hp : ∀ i, p i ≤ k*((∑ d ∈ D, e i d) + s) + 2 * q i) :
    weighted μ p ≤ k*((∑ d ∈ D, weighted μ (fun i => e i d)) + s) + 2 * weighted μ q := by
  apply le_trans (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hp i) (hμ i))
  unfold weighted
  simp only [mul_add,sum_add_distrib,mul_left_comm (μ _) (k:ℝ),mul_left_comm (μ _) 2]
  have h₁ : (∑ i, μ i * ∑ d ∈ D, e i d) = ∑ d ∈ D, ∑ i, μ i * e i d := by
    simp_rw [mul_sum]
    rw [sum_comm]
  rw [← mul_sum,← mul_sum,← mul_sum,h₁,← sum_mul,hu,one_mul]

end
end LinearTest.Framing
