import Recovery.TimeCoarse
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Floor

/-! # Exact rational rounding for the external nine-symbol test -/
namespace LinearTest.Time

/-- At a tie the lower endpoint is included, as prescribed by round. -/
theorem round_eighths (a b t : ℕ) (z : ℚ) (hl : (t : ℚ) ≤ 8*z) (hu : 8*z < t+1) :
    round ((a:ℚ)/8 + z - (b:ℚ)/8) = round ((a:ℚ)/8 + (t:ℚ)/8 - (b:ℚ)/8) := by
  rw [round_eq,round_eq]
  apply le_antisymm
  · rw [Int.le_floor]
    let k := ⌊(a:ℚ)/8 + z - (b:ℚ)/8 + 1/2⌋
    have hk : (k:ℚ) ≤ (a:ℚ)/8 + z - (b:ℚ)/8 + 1/2 := Int.floor_le _
    have hi : 8*(k:ℚ) < a + (t:ℚ) - b + 4 + 1 := by linarith
    have hj : 8*k < (a:ℤ) + t - b + 4 + 1 := by exact_mod_cast hi
    have hr : 8*k ≤ (a:ℤ) + t - b + 4 := by omega
    have hs : 8*(k:ℚ) ≤ a + (t:ℚ) - b + 4 := by exact_mod_cast hr
    change (k:ℚ) ≤ _
    linarith
  · apply Int.floor_mono
    linarith

theorem round_top {m : ℕ} (a b : ℕ) (x : Digits m) :
    round ((a:ℚ)/8 + ((num x).val : ℚ)/(↑(2^m:ℕ):ℚ) - (b:ℚ)/8) =
      round ((a:ℚ)/8 + ((top x).val:ℚ)/8 - (b:ℚ)/8) := by
  apply round_eighths
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (top_bounds x).1
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm ((_:ℚ)+1)]
    exact_mod_cast (top_bounds x).2

end LinearTest.Time
