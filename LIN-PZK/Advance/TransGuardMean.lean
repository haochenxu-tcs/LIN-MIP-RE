import Advance.PathDirectCosts
/-! # Averaging the guard estimate over copies, occurrences and ranks
Each occurrence has its own permutation. No independence of the
addresses of different occurrences is used. -/
noncomputable section
namespace LinearTest.Framing
open Finset Equiv ExpanderMass BitGame BitGame.ExternalPorts
open scoped BigOperators Classical

theorem guard_point_mean {X : Type} [Fintype X] [Nonempty X] {t : ℝ} (Y : Perm X)
    (site amb cost : X → ℝ) (valid : X → Prop)
    (hp : ∀ x, cost x ≤ 2*(t + 2*site (Y x) + site x + amb x) +
      (if ¬valid x then (1:ℝ) else 0)) :
    (𝔼 x, cost x) ≤ 2*t + 6*(𝔼 x, site x) + 2*(𝔼 x, amb x) +
      density {x | ¬valid x} := by
  have he : (𝔼 x, site (Y x)) = (𝔼 x, site x) :=
    Fintype.expect_equiv Y _ _ (fun _ => rfl)
  refine (expect_le_expect (s:=univ) fun x _ => hp x).trans ?_
  rw [dens]
  simp only [expect_add_distrib,← mul_expect,Fintype.expect_const,he]
  exact le_of_eq (by ring)

section
variable {X Z O D : Type} [Fintype X] [Fintype Z] [Nonempty Z]
    [Fintype O] [Fintype D] {t : ℝ} {k : ℕ}
    (q : Z → Fin k → X → ℝ) (v c : Z → Fin k → D → X → ℝ) (m : O → D → ℝ)

theorem guard_slots_mean
    (hp : ∀ z i g, (𝔼 x, c z i g x) ≤ 2*t + 6*(𝔼 x, q z i x) +
      2*(𝔼 x, v z i g x) + ∑ o, m o g) :
    (𝔼 z, ∑ i, ∑ g, 𝔼 x, c z i g x) ≤
      (k:ℝ)*Fintype.card D*(2*t) +
      6*Fintype.card D*(𝔼 z, 𝔼 x, ∑ i, q z i x) +
      2*(𝔼 z, ∑ i, ∑ g, 𝔼 x, v z i g x) +
      (k:ℝ)*(∑ o, ∑ g, m o g) := by
  have h₁ (z : Z) (i : Fin k) :
      (∑ g, 𝔼 x, c z i g x) ≤ (Fintype.card D:ℝ)*(2*t) +
        6*Fintype.card D*(𝔼 x, q z i x) + 2*(∑ g, 𝔼 x, v z i g x) +
        (∑ o, ∑ g, m o g) := by
    refine (sum_le_sum (s:=univ) fun g _ => hp z i g).trans ?_
    apply le_of_eq
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    rw [show (∑ g, ∑ o, m o g) = ∑ o, ∑ g, m o g by rw [sum_comm]]
    ring
  have h₂ (z : Z) :
      (∑ i, ∑ g, 𝔼 x, c z i g x) ≤ (k:ℝ)*Fintype.card D*(2*t) +
        6*Fintype.card D*(𝔼 x, ∑ i, q z i x) +
        2*(∑ i, ∑ g, 𝔼 x, v z i g x) + (k:ℝ)*(∑ o, ∑ g, m o g) := by
    refine (sum_le_sum (s:=univ) fun i _ => h₁ z i).trans ?_
    apply le_of_eq
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,expect_sum_comm]
    ring
  have ht := expect_le_expect (s:=univ) fun z _ => h₂ z
  simpa only [expect_add_distrib,← mul_expect,Fintype.expect_const] using ht

end

theorem guard_ranks_mean {I O D : Type} [Fintype I] [Fintype O] [Fintype D]
    (μ : I → ℝ) (p q v : I → ℝ) (m : I → O → D → ℝ) (b c d : ℝ)
    (hn : ∀ i, 0 ≤ μ i) (hu : ∑ i, μ i = 1)
    (hp : ∀ i, p i ≤ b + c*q i + 2*v i + d*(∑ o, ∑ g, m i o g)) :
    weighted μ p ≤ b + c*weighted μ q + 2*weighted μ v +
      d*(∑ o, ∑ g, weighted μ (fun i => m i o g)) := by
  refine (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hp i) (hn i)).trans ?_
  have he : (∑ i, μ i * ∑ o, ∑ g, m i o g) = ∑ o, ∑ g, ∑ i, μ i * m i o g := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  unfold weighted
  simp only [mul_add,sum_add_distrib,mul_left_comm (μ _) c,mul_left_comm (μ _) 2,
    mul_left_comm (μ _) d,← mul_sum,he]
  rw [← sum_mul,hu,one_mul]

end LinearTest.Framing
