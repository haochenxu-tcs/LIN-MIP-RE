import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Real.Basic

/-!
A common interface for residual estimates in the word and parity constructions.
The proofs do not require separation and so also apply to pseudometrics.
-/

namespace LinearTest

variable {G : Type*} [Group G]

/-- A real-valued bi-invariant pseudometric on a group. -/
structure BiInvariant (d : G → G → ℝ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  left : ∀ a x y, d (a * x) (a * y) = d x y
  right : ∀ a x y, d (x * a) (y * a) = d x y

namespace BiInvariant

variable {d : G → G → ℝ} (hd : BiInvariant d)
include hd

theorem mul (x y z t : G) : d (x * y) (z * t) ≤ d x z + d y t := by
  simpa only [hd.left, hd.right] using hd.triangle (x * y) (z * y) (z * t)

theorem nonneg (x y : G) : 0 ≤ d x y := by
  have h := hd.triangle x y x
  rw [hd.self, hd.symm y x] at h
  exact le_of_not_gt fun hneg => (not_lt_of_ge h) (add_neg hneg hneg)

theorem inv (x y : G) : d x⁻¹ y⁻¹ = d x y := by
  rw [← hd.left x, ← hd.right y]
  simpa using hd.symm y x

end BiInvariant
end LinearTest
