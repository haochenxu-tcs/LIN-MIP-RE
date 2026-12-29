import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Nat

/-! # Choosing a common slowly growing Cartesian power (P §5) -/
namespace LinearTest.Sofic
open Filter
open scoped Topology

/-- The same exponent can grow slowly enough for countably many errors
along any filter refining the cofinite tails. No sign restriction on the
error sequences is needed. -/
theorem slow {J : Type} [Countable J] {l : Filter ℕ} (hl : l ≤ atTop)
    (ε : J → ℕ → ℝ) (he : ∀ j, Tendsto (ε j) l (𝓝 0)) :
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r l atTop ∧
      ∀ j, Tendsto (fun n => (r n : ℝ) * ε j n) l (𝓝 0) := by
  classical
  obtain ⟨f,hf⟩ := exists_injective_nat J
  let good := fun n k : ℕ => ∀ j, f j ≤ k → (k : ℝ) * |ε j n| < 1 / (k : ℝ)
  have hg (k : ℕ) (hk : 0 < k) : ∀ᶠ n in l, good n k := by
    have hset : {j | f j ≤ k}.Finite := (Set.finite_Iic k).preimage hf.injOn
    refine (eventually_all_finite hset).mpr ?_
    intro j _
    have ht := (he j).abs.const_mul (k : ℝ)
    rw [abs_zero,mul_zero] at ht
    exact ht.eventually_lt_const (by positivity)
  let P := fun n k => k = 1 ∨ good n k
  let r := fun n : ℕ => Nat.findGreatest (P n) (n+1)
  have h₁ (n : ℕ) : P n 1 := Or.inl rfl
  have hr : Tendsto r l atTop := by
    apply tendsto_atTop.2
    intro k
    have ht : ∀ᶠ n in l, k ≤ n := hl (eventually_ge_atTop k)
    filter_upwards [ht,hg (k+1) (Nat.succ_pos _)] with n hn hv
    exact (Nat.le_succ _).trans (Nat.le_findGreatest (P := P n) (Nat.succ_le_succ hn) (Or.inr hv))
  refine ⟨r,fun n => Nat.le_findGreatest (P := P n) (Nat.succ_pos n) (h₁ n),hr,?_⟩
  intro j
  refine squeeze_zero_norm' ?_ (tendsto_one_div_atTop_nhds_zero_nat.comp hr)
  filter_upwards [hr.eventually (eventually_ge_atTop (f j)),
    hr.eventually (eventually_ge_atTop 2)] with n hj hn
  have hp : P n (r n) := Nat.findGreatest_spec (P := P n) (Nat.succ_pos n) (h₁ n)
  have h : good n (r n) := hp.resolve_left (by omega)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (h j hj).le

end LinearTest.Sofic
