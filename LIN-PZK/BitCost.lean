import Local
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary arithmetic for the fixed plans

A digit step reads a constant number of Boolean registers or list cells,
updates the registers by a fixed truth table, and emits at most one bit.
Words are least-significant bit first and may end in high zeroes. The
lengths that schedule a scan can also be obtained by a linear pass.
No arithmetic on arbitrary naturals is charged as a digit step.
-/

namespace PZK.Binary

abbrev B := List Bool

def val : B → ℕ
  | [] => 0
  | a :: x => a.toNat + 2 * val x

theorem val_lt (x : B) : val x < 2 ^ x.length := by
  induction x with
  | nil => decide
  | cons a x ih => rw [val,List.length_cons,pow_succ]; cases a <;> simp <;> omega

theorem val_bits (n : ℕ) : val n.bits = n := by
  induction n using Nat.binaryRec' with
  | z => simp [val]
  | f b n h ih =>
    rw [Nat.bits_append_bit _ _ h, val, ih]
    cases b <;> simp [Nat.bit]
    omega

theorem size_val (x : B) : (val x).size ≤ x.length := Nat.size_le.mpr (val_lt x)

def bit (x : B) := x.headD false

theorem expand (x : B) : val x = (bit x).toNat + 2 * val x.tail := by
  cases x <;> rfl

private def carry (a b c : Bool) := (a && b) || (a && c) || (b && c)

private theorem full_add (a b c : Bool) :
    (a ^^ b ^^ c).toNat + 2 * (carry a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

def ripple : ℕ → B → B → Bool → B
  | 0, _, _, c => [c]
  | n+1, x, y, c =>
    (bit x ^^ bit y ^^ c) :: ripple n x.tail y.tail (carry (bit x) (bit y) c)

theorem ripple_len (n : ℕ) (x y : B) (c : Bool) : (ripple n x y c).length = n+1 := by
  induction n generalizing x y c with
  | zero => rfl
  | succ n ih => simp only [ripple,List.length_cons,ih]

private theorem ripple_val (n : ℕ) (x y : B) (c : Bool)
    (hx : x.length ≤ n) (hy : y.length ≤ n) :
    val (ripple n x y c) = val x + val y + c.toNat := by
  induction n generalizing x y c with
  | zero =>
    simp only [nonpos_iff_eq_zero,List.length_eq_zero_iff] at hx hy
    simp [hx,hy,ripple,val]
  | succ n ih =>
    rw [ripple,val,ih _ _ _ (by simp;omega) (by simp;omega),expand x,expand y]
    have := full_add (bit x) (bit y) c
    omega

def add (x y : B) := ripple (max x.length y.length) x y false

@[simp] theorem add_val (x y : B) : val (add x y) = val x + val y := by
  rw [add,ripple_val _ _ _ _ (le_max_left _ _) (le_max_right _ _)]
  simp

@[simp] theorem add_len (x y : B) : (add x y).length = max x.length y.length + 1 :=
  ripple_len _ _ _ _

/-- A more significant mismatch overrides the previous comparison. -/
def compareLoop : ℕ → B → B → Bool → Bool
  | 0, _, _, flag => flag
  | n+1, x, y, flag =>
    compareLoop n x.tail y.tail (if bit x = bit y then flag else bit y)

private theorem compareLoop_spec (n : ℕ) (x y : B) (f : Bool)
    (hx : x.length ≤ n) (hy : y.length ≤ n) :
    compareLoop n x y f = true ↔ val x < val y ∨ (val x = val y ∧ f = true) := by
  induction n generalizing x y f with
  | zero =>
    simp only [nonpos_iff_eq_zero,List.length_eq_zero_iff] at hx hy
    simp [hx,hy,compareLoop]
  | succ n ih =>
    rw [compareLoop, ih _ _ _ (by simp;omega) (by simp;omega), expand x, expand y]
    cases bit x <;> cases bit y <;> cases f <;> simp <;> omega

def less (x y : B) := compareLoop (max x.length y.length) x y false

@[simp] theorem less_spec (x y : B) : less x y = true ↔ val x < val y := by
  rw [less,compareLoop_spec _ _ _ _ (le_max_left _ _) (le_max_right _ _)]
  simp

/-- Multiply by scanning one operand from its highest bit downwards.
The zero shift is the insertion of a single low bit. -/
def mul : B → B → B
  | [], _ => []
  | a :: x, y =>
    let z := false :: mul x y
    if a then add z y else z

@[simp] theorem mul_val (x y : B) : val (mul x y) = val x * val y := by
  induction x with
  | nil => simp [mul,val]
  | cons a x ih => cases a <;> simp [mul,val,ih] <;> ring

theorem mul_len (x y : B) : (mul x y).length ≤ 2*x.length + y.length := by
  induction x with
  | nil => simp [mul]
  | cons a x ih =>
    cases a <;> simp only [mul,Bool.false_eq_true,if_false,if_true,add_len,List.length_cons] <;> omega

/-- One charge per shift, plus one for each digit processed by ripple. -/
def mulSteps : B → B → ℕ
  | [], _ => 1
  | a :: x, y =>
    mulSteps x y + 1 + if a then (add (false :: mul x y) y).length else 0

theorem mul_cost (x y : B) :
    mulSteps x y ≤ 1 + x.length * (2*x.length + y.length + 1) := by
  induction x with
  | nil => simp [mulSteps]
  | cons a x ih =>
    rw [mulSteps,List.length_cons,add_len,List.length_cons]
    have h := mul_len x y
    have upper : (if a then max ((mul x y).length+1) y.length + 1 else 0)
        ≤ 2*(x.length+1)+y.length := by split <;> omega
    nlinarith

def pair (x y : B) : B :=
  if less x y then add (mul y y) x else add (add (mul x x) x) y

theorem pair_val (x y : B) : val (pair x y) = Nat.pair (val x) (val y) := by
  unfold pair Nat.pair
  simp only [less_spec]
  split <;> simp

def pairSteps (x y : B) : ℕ :=
  max x.length y.length + 1 +
  if less x y then mulSteps y y + (add (mul y y) x).length
  else mulSteps x x + (add (mul x x) x).length + (add (add (mul x x) x) y).length

theorem pair_cost (x y : B) (n : ℕ) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    (pair x y).length ≤ 3*n+2 ∧ pairSteps x y ≤ 12*(n+1)^2 := by
  have mx := mul_len x x
  have my := mul_len y y
  have tx := (mul_cost x x).trans (Nat.add_le_add_left
    (Nat.mul_le_mul hx (show 2*x.length+x.length+1 ≤ 3*n+1 by omega)) _)
  have ty := (mul_cost y y).trans (Nat.add_le_add_left
    (Nat.mul_le_mul hy (show 2*y.length+y.length+1 ≤ 3*n+1 by omega)) _)
  have h : n * (3*n+1) + 7*n + 5 ≤ 12*(n+1)^2 := by nlinarith
  unfold pair pairSteps
  split <;> simp only [add_len] <;> omega

end PZK.Binary
