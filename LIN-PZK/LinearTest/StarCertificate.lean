import LinearTest.StarCore
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
An integer certificate for the third difference in a central direction.
In lattice coordinates (a,b,c), a row-affine chamber word has values
A(b,c) + a B(b,c). The following combination of line second differences
annihilates B, leaving the pure third difference of A in c.
-/
namespace LinearTest.Star
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem central_identity (A B : ℤ → ℤ → ZMod p)
    (h : ∀ a b c : ℤ, -2 ≤ a → a ≤ 2 → -1 ≤ b → b ≤ 1 → -2 ≤ c → c ≤ 3 →
      (A (b-1) (c-a) + a * B (b-1) (c-a)) -
      2 * (A b c + a * B b c) +
      (A (b+1) (c+a) + a * B (b+1) (c+a)) = 0) :
    12 * (A 0 2 - 3 * A 0 1 + 3 * A 0 0 - A 0 (-1)) = 0 := by
  have H0 := h (0) (-1) (-2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1 := h (0) (-1) (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2 := h (0) (-1) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H3 := h (0) (-1) (1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H4 := h (0) (0) (-2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H5 := h (0) (0) (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H6 := h (0) (0) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H7 := h (0) (0) (1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H8 := h (0) (0) (2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H9 := h (0) (1) (-2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H10 := h (0) (1) (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H11 := h (0) (1) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H12 := h (0) (1) (1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H13 := h (-1) (-1) (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H14 := h (-1) (-1) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H15 := h (-1) (0) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H16 := h (-1) (0) (1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H17 := h (-1) (1) (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H18 := h (-1) (1) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H19 := h (-1) (1) (1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H20 := h (-1) (1) (2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H21 := h (1) (-1) (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H22 := h (1) (-1) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H23 := h (1) (-1) (1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H24 := h (1) (-1) (2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H25 := h (1) (0) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H26 := h (1) (0) (1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H27 := h (1) (1) (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H28 := h (1) (1) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H29 := h (-2) (1) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H30 := h (-2) (1) (1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H31 := h (2) (-1) (0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H32 := h (2) (-1) (1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only [Int.cast_ofNat, Int.cast_zero, Int.cast_neg, Int.cast_one] at H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  linear_combination
    (1) * H0 +
    (1) * H1 +
    (-2) * H2 +
    (2) * H3 +
    (2) * H4 +
    (6) * H5 +
    (-10) * H6 +
    (14) * H7 +
    (-4) * H8 +
    (1) * H9 +
    (1) * H10 +
    (-2) * H11 +
    (2) * H12 +
    (1) * H13 +
    (-1) * H14 +
    (-6) * H15 +
    (2) * H16 +
    (-2) * H17 +
    (-2) * H18 +
    (1) * H19 +
    (-1) * H20 +
    (-2) * H21 +
    (-2) * H22 +
    (1) * H23 +
    (-1) * H24 +
    (-6) * H25 +
    (2) * H26 +
    (1) * H27 +
    (-1) * H28 +
    (1) * H29 +
    (1) * H30 +
    (1) * H31 +
    (1) * H32

end LinearTest.Star
