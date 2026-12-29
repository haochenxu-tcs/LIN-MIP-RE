import LinearTest.Carry
import LinearTest.Probe
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lifting fitted frequencies

H.2(i,ii): pass from chordal error to real representatives, including
the quantitative Markov estimate used by the true-carry argument.
-/

noncomputable section
namespace LinearTest.Lift
open Finset
open scoped BigOperators ComplexConjugate
open LinearTest.Probe (phase phase_norm phase_dist)
open LinearTest.Product (Phase)

/-- A lift nearest the bin b, where p is any real representative. -/
def nearest (p b : ℝ) : ℝ := p - round (p - b)

theorem nearest_close (p b : ℝ) : |nearest p b - b| ≤ 1 / 2 := by
  rw [nearest, sub_right_comm]
  exact abs_sub_round _

theorem nearest_bounded {p b : ℝ} (hb : |b| ≤ 1 / 2) : |nearest p b| ≤ 1 := by
  have h := abs_add_le (nearest p b - b) b
  rw [sub_add_cancel] at h
  linarith only [h, nearest_close p b, hb]

theorem nearest_mod (p b : ℝ) : (nearest p b : Phase) = (p : Phase) := by
  have hi (k : ℤ) : ((k : ℝ) : Phase) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by rw [zsmul_eq_mul, mul_one]⟩
  rw [nearest, AddCircle.coe_sub, hi, sub_zero]

theorem phase_nearest (p b : ℝ) : phase (nearest p b) = phase p := by
  have hh := congrArg Product.e (nearest_mod p b)
  simpa only [Product.e, AddCircle.toCircle_apply_mk, div_one, phase] using hh

/-- Squared chordal distance is 2 - 2 cos of the angular discrepancy. -/
theorem chord_sq (x : ℝ) : ‖phase x - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * x) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, phase_norm,
    Complex.normSq_one, map_one, mul_one, phase, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  ring

/-- Jordan's inequality, in turns, on the nearest-lift interval. -/
theorem chord_lower {x : ℝ} (hx : |x| ≤ 1/2) : 4 * |x| ≤ ‖phase x - 1‖ := by
  have hp := Real.pi_pos
  have hbound : |2 * Real.pi * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hx hp.le]
  have hcos := Real.cos_le_one_sub_mul_cos_sq hbound
  have he : 2 / Real.pi ^ 2 * (2 * Real.pi * x) ^ 2 = 8 * x ^ 2 := by
    field_simp
    ring
  rw [he] at hcos
  have hsq : (4 * |x|)^2 ≤ ‖phase x - 1‖ ^ 2 := by
    rw [chord_sq, mul_pow, sq_abs]
    linarith only [hcos]
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg _)))

theorem distance (p b : ℝ) : 4 * |nearest p b - b| ≤ ‖phase p - phase b‖ := by
  have h := chord_lower (nearest_close p b)
  rwa [← phase_dist, phase_nearest] at h

theorem scalar {p b q : ℝ} (h : ‖phase p - phase b‖ ≤ 5 * q) :
    |nearest p b - b| ≤ 5 * q / 4 := by
  linarith only [distance p b, h]

theorem scalar_range {p b q : ℝ} (h : ‖phase p - phase b‖ ≤ 5 * q)
    (hq : q ≤ 1 / 10^6) (hb : |b| ≤ 1 / 220) : |nearest p b| < 1 / 200 := by
  have hh := abs_add_le (nearest p b - b) b
  rw [sub_add_cancel] at hh
  linarith only [scalar h, hh, hb, hq]

/-- Recover the exact physical unit from its fitted 1024th-power test. -/
theorem physical_unit {p b q : ℝ} (h : ‖phase p - phase b‖ ≤ 5 * q)
    (hq : q ≤ 1 / 10^6) (hl : 1 / 1500 ≤ b) (hr : b ≤ 1 / 700)
    (hu : ((1024 * p : ℝ) : Phase) = 0) : nearest p b = 1 / 1024 := by
  have hz : ((1024 * nearest p b : ℝ) : Phase) = 0 := by
    rw [nearest, mul_sub, AddCircle.coe_sub, hu]
    have h' : ((1024 * (round (p - b) : ℝ) : ℝ) : Phase) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨1024 * round (p - b), by rw [zsmul_eq_mul, mul_one]; push_cast; rfl⟩
    rw [h', sub_zero]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  rw [zsmul_eq_mul, mul_one] at hk
  obtain ⟨ha, hc⟩ := abs_le.mp (scalar h)
  have hk₀ : 0 < (k : ℝ) := by linarith only [hl, hq, ha, hk]
  have hk₂ : (k : ℝ) < 2 := by linarith only [hr, hq, hc, hk]
  have hi₀ : 0 < k := by exact_mod_cast hk₀
  have hi₂ : k < 2 := by exact_mod_cast hk₂
  have he : k = 1 := by omega
  rw [he, Int.cast_one] at hk
  linarith only [hk]

variable {M : ℕ} [NeZero M]

/-- The chordal L² estimate 5q yields at most 1600q² lift exceptions.
The conversion is on the actual uniformly sampled chart. -/
theorem outliers (p b : ZMod M → ℝ) {q : ℝ}
    (h : (𝔼 z, ‖phase (p z) - phase (b z)‖^2) ≤ (5 * q)^2) :
    (failures (Carry.Near (fun z => nearest (p z) (b z)) b) : ℝ) ≤ 1600 * q^2 * M := by
  classical
  let P := Carry.Near (fun z => nearest (p z) (b z)) b
  have hm : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀ hm] at h
  have he : (failures P : ℝ) = ∑ z, if ¬ P z then (1 : ℝ) else 0 := by
    rw [sum_boole]
    simp only [failures, card_filter]
  change (failures P : ℝ) ≤ _
  rw [he]
  calc
    _ ≤ ∑ z, 64 * ‖phase (p z) - phase (b z)‖^2 := by
      apply sum_le_sum
      intro z _
      split
      · rename_i hz
        have hl : 1 / 32 < |nearest (p z) (b z) - b z| := lt_of_not_ge hz
        have hd : 1 / 8 ≤ ‖phase (p z) - phase (b z)‖ := by
          linarith only [hl, distance (p z) (b z)]
        linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hd 2]
      · positivity
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [h]

end LinearTest.Lift
