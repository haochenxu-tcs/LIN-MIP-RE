import Recovery.AlgebraRate

/-! # Explicit compatibility of the two error scales in ALT Proposition 3.6 -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix

theorem scales {η : ℝ} (hp : 0 < η) (hs : η ≤ 1/32) :
    ∃ γ t : ℝ, 0 < γ ∧ γ ≤ η ∧ γ ≤ 1 ∧ 1 ≤ t ∧
      γ^16 = Real.exp (-(η^4)⁻¹) ∧
      13061 * γ^2 ≤ Real.exp (-(48*t)) ∧
      108 / Real.sqrt t = 3456 * η^2 ∧ 3 / Real.sqrt t ≤ 3 * η := by
  let r := (32 * η^2)⁻¹
  have hr : 0 < r := by unfold r;positivity
  have h1 : 32 ≤ r := by
    unfold r
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hp.le hs 2]
  have h2 : 1 ≤ η * r := by
    unfold r
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs hp.le]
  let t := r^2
  have ht : 1 ≤ t := one_le_pow₀ (by linarith only [h1] : 1 ≤ r)
  have ht' : 1024 ≤ t := by
    unfold t
    nlinarith only [h1]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let γ := Real.exp (-(64*t))
  have hγ : γ ≤ η := by
    unfold γ
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    have h3 : r ≤ t := by unfold t;nlinarith only [h1]
    linarith only [h3,ht,Real.add_one_le_exp (64*t)]
  refine ⟨γ,t,Real.exp_pos _,hγ,hγ.trans (by linarith only [hs]),ht,?_,?_,?_,?_⟩
  · unfold γ t r
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    <;> ring
  · have hb : 13061 ≤ Real.exp (80*t) := by
      linarith only [ht',Real.add_one_le_exp (80*t)]
    refine (mul_le_mul_of_nonneg_right hb (sq_nonneg γ)).trans_eq ?_
    unfold γ
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    push_cast
    ring
  · unfold t
    rw [Real.sqrt_sq hr.le]
    unfold r
    rw [div_inv_eq_mul]
    ring
  · unfold t
    rw [Real.sqrt_sq hr.le]
    unfold r
    rw [div_inv_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hs hp.le]

end LinearTest.Internal.Improvement
