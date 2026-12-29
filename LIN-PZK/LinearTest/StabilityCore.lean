import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Hamming costs for finite permutation stability (P A1) -/

noncomputable section
namespace LinearTest.Stability
open Finset
open scoped BigOperators Classical

variable {F X : Type} [Group F] [Fintype F] [Fintype X] [Nonempty X]

def fail {α : Type} (u v : α) : ℝ := if u = v then 0 else 1

@[simp] theorem fail_self {α : Type} (u : α) : fail u u = 0 := by simp [fail]

theorem fail_ne {α : Type} {u v : α} (h : u ≠ v) : fail u v = 1 := by simp [fail,h]

theorem fail_nonneg {α : Type} (u v : α) : 0 ≤ fail u v := by
  unfold fail
  split <;> norm_num

def d (u v : F → X) := 𝔼 g, fail (u g) (v g)

def center (V : F → Equiv.Perm X) (x : X) := fun g => V g x

def shift (h : F) (u : F → X) := fun g => u (g*h)

def err (V : F → Equiv.Perm X) (x : X) (h : F) :=
  d (shift h (center V x)) (center V (V h x))

def Good (V : F → Equiv.Perm X) (t : ℝ) (x : X) :=
  (𝔼 h, err V x h) ≤ t ^ 2

def defect (V : F → Equiv.Perm X) (h : F) :=
  𝔼 g, 𝔼 x, fail (V (g*h) x) (V g (V h x))

def eps (V : F → Equiv.Perm X) := 𝔼 h, defect V h

omit [Fintype X] [Nonempty X] in
theorem err_nonneg (V : F → Equiv.Perm X) (x : X) (h : F) : 0 ≤ err V x h := by
  unfold err d
  exact expect_nonneg fun _ _ => fail_nonneg _ _

end LinearTest.Stability
