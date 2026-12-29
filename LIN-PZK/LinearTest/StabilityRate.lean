import LinearTest.StabilityEstimate
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A common threshold for vanishing permutation defects (P (A1))

The added reciprocal handles zero defects, and the fixed cap keeps
the finite stability estimate applicable to every term of a sequence.
-/
noncomputable section
namespace LinearTest.Stability
open Filter
open scoped Topology

def radius (a : ℝ) (i : ℕ) : ℝ :=
  min (1/16) (Real.sqrt (Real.sqrt a) + 1/((i:ℝ)+1))

theorem radius_pos (a : ℝ) (i : ℕ) : 0 < radius a i := by unfold radius; positivity

theorem radius_lt (a : ℝ) (i : ℕ) : radius a i < 1/8 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

theorem radius_bound {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    a / radius a i ^ 2 ≤ 256*a + Real.sqrt a := by
  rw [div_le_iff₀ (pow_pos (radius_pos _ _) _)]
  unfold radius
  rcases le_total (1/16 : ℝ) (Real.sqrt (Real.sqrt a) + 1/((i:ℝ)+1)) with h|h
  · rw [min_eq_left h]
    linarith [Real.sqrt_nonneg a]
  · rw [min_eq_right h]
    have hb : Real.sqrt a ≤ (Real.sqrt (Real.sqrt a) + 1/((i:ℝ)+1))^2 :=
      (Real.sq_sqrt (Real.sqrt_nonneg a)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) _)
    exact le_trans (show a ≤ Real.sqrt a * Real.sqrt a by rw [← sq,Real.sq_sqrt ha])
      (mul_le_mul (le_add_of_nonneg_left (by positivity)) hb (Real.sqrt_nonneg _) (by positivity))

theorem radius_limit {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun i => radius (a i) i) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1/16:ℝ))).min
    (ha.sqrt.sqrt.add tendsto_one_div_add_atTop_nhds_zero_nat)
  simpa only [Real.sqrt_zero,zero_add,min_eq_right (by norm_num : (0:ℝ) ≤ 1/16)] using h

theorem radius_cost {a : ℕ → ℝ} (h0 : ∀ i, 0 ≤ a i) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun i => a i / radius (a i) i ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => div_nonneg (h0 i) (sq_nonneg _))
    (fun i => radius_bound (h0 i) i) ?_
  simpa only [mul_zero,Real.sqrt_zero,zero_add] using (ha.const_mul 256).add ha.sqrt

theorem radius_linear {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    a / radius a i ≤ a / radius a i ^ 2 := by
  have ht := radius_pos a i
  have hu : radius a i ≤ 1 := (radius_lt a i).le.trans (by norm_num)
  exact div_le_div_of_nonneg_left ha (pow_pos ht 2) (by rw [sq]; exact mul_le_of_le_one_right ht.le hu)

end LinearTest.Stability
