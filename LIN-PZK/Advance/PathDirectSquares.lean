import Advance.PathDirectAverage

/-! # Passing from mean square norm error to the mean cost of all slots.
The arity may be zero and the joint sampling space may vary with n. -/
noncomputable section
namespace LinearTest.Framing
open Finset Filter
open scoped Classical Topology BigOperators

theorem slots_sq {Z : Type} [Fintype Z] [Nonempty Z] {k : ℕ} (b : Z → Fin k → ℝ) :
    (𝔼 z, ∑ i, b z i)^2 ≤ k * (𝔼 z, ∑ i, (b z i)^2) := by
  have hm : (𝔼 z, ∑ i, b z i)^2 ≤ 𝔼 z, (∑ i, b z i)^2 := by
    simpa only [one_pow,one_mul,Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ (fun _ : Z => (1:ℝ)) (fun z => ∑ i, b z i)
  rw [mul_expect]
  refine hm.trans (expect_le_expect fun z _ => ?_)
  simpa only [one_pow,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ)) (b z)

theorem slots_limit {Z : ℕ → Type} [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    {k : ℕ} (b : ∀ n, Z n → Fin k → ℝ) (hn : ∀ n z i, 0 ≤ b n z i)
    (h : Tendsto (fun n => 𝔼 z, ∑ i, (b n z i)^2) atTop (𝓝 0)) :
    Tendsto (fun n => 𝔼 z, ∑ i, b n z i) atTop (𝓝 0) := by
  have ht := (h.const_mul (k:ℝ)).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht
  exact squeeze_zero (fun n => expect_nonneg fun z _ => sum_nonneg fun i _ => hn n z i)
    (fun n => Real.le_sqrt_of_sq_le (slots_sq (b n))) ht

end LinearTest.Framing
