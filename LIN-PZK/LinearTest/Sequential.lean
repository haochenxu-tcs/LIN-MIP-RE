import LinearTest.Reduction
import LinearTest.Unrestricted

/-!
# The first sequential soundness step of P §6

The inputs, local dimensions, and output tracial dimensions may all vary.
There is no attainment assumption on entangled value.
-/
noncomputable section
namespace LinearTest.Sequential

open Game Filter Matrix Finset
open scoped BigOperators Topology

/-- One finite-dimensional reflection per shared variable, with one budget
controlling the product and every commutator simultaneously in each row. -/
structure Tuple (G : LCS) where
  n : Type
  [finite : Fintype n]
  [decEq : DecidableEq n]
  positive : 0 < Fintype.card n
  U : Fin G.vars → unitaryGroup n ℂ
  e : Fin G.rows → ℝ
  involutive : ∀ j, U j * U j = 1
  residual : ∀ r, Rows.Residual (fun i => U (G.port r i)) (G.rhs r) (e r)

theorem Tuple.nonneg {G : LCS} (T : Tuple G) (r : Fin G.rows) : 0 ≤ T.e r :=
  (sq_nonneg _).trans (T.residual r).1

theorem factor_mono {k K : ℕ} (hk : k ≤ K) : Rows.factor k ≤ Rows.factor K := by
  have h : (k : ℝ) ≤ K := by exact_mod_cast hk
  unfold Rows.factor
  exact mul_le_mul (max_le_max le_rfl h) h (by positivity) (by positivity)

/-- If a bounded-width family has no uniform gap, there is a sequence of
no-instances with actual strategy losses and tracial row budgets both
converging to zero under the verifier's own tape laws. -/
theorem of_no_uniform_gap {X : Type*} (G : X → LCS) (yes : X → Prop) {K : ℕ}
    (hw : ∀ x, ¬yes x → (G x).maxArity ≤ K)
    (hg : ¬ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ x, ¬yes x → value (G x) ≤ s) :
    ∃ (x : ℕ → X) (S : ∀ i, Strategy (G (x i))) (T : ∀ i, Tuple (G (x i))),
      (∀ i, ¬yes (x i)) ∧
      Tendsto (fun i => 1 - score (S i)) atTop (𝓝 0) ∧
      (∀ i, (𝔼 t, (T i).e ((G (x i)).draw t)) ≤
        28 * Rows.factor K * Real.sqrt (1 - score (S i))) ∧
      Tendsto (fun i => 𝔼 t, (T i).e ((G (x i)).draw t)) atTop (𝓝 0) := by
  classical
  rw [Reduction.uniform_gap_iff, not_not] at hg
  obtain ⟨x, S, hx, hS⟩ := hg
  have htuple (i : ℕ) : ∃ T : Tuple (G (x i)),
      (𝔼 t, T.e ((G (x i)).draw t)) ≤ 28 * Rows.factor K * Real.sqrt (1 - score (S i)) := by
    obtain ⟨n, fn, dn, hn, U, e, hu, he, hb⟩ := Rows.lemma_3_2 (S i)
    refine ⟨@Tuple.mk _ n fn dn hn U e hu he, hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (factor_mono (hw _ (hx i))) (by norm_num)) (Real.sqrt_nonneg _)
  choose T hT using htuple
  refine ⟨x, S, T, hx, hS, hT, ?_⟩
  apply squeeze_zero (fun i => expect_nonneg fun t _ => (T i).nonneg _) hT
  simpa only [Real.sqrt_zero, mul_zero] using hS.sqrt.const_mul (28 * Rows.factor K)

end LinearTest.Sequential
