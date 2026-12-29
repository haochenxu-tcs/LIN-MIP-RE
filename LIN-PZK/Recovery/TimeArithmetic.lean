import Recovery.TimeBinary
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Fixed scan programs for arithmetic in ℤ/(2^m)
All word values in this module serve as specifications. The programs
perform only finite-alphabet transitions. They work also at width zero.
-/
namespace LinearTest.Time

abbrev R (m : ℕ) := ZMod (2^m)
variable {m : ℕ}

def num (x : Digits m) : R m := (read x : R m)

theorem num_val (x : Digits m) : (num x).val = read x :=
  ZMod.val_cast_of_lt (read_lt x)

theorem width_zero (m : ℕ) : (2 : R m)^m = 0 := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^m)

theorem num_ripple (c : Bool) (x y : Digits m) :
    num (ripple c x y) = num x + num y + (c.toNat : R m) := by
  have h := congrArg (fun a : ℕ => (a : R m)) (ripple_spec c x y)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    width_zero,zero_mul,add_zero] at h
  exact h.symm

theorem num_zero (m : ℕ) : num (fun _ : Fin m => false) = 0 := by
  rw [num, read_zero, Nat.cast_zero]

theorem num_not (x : Digits m) : num (fun i => !x i) + 1 = -num x := by
  have h := congrArg (fun a : ℕ => (a : R m)) (complement x)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,width_zero] at h
  apply eq_neg_of_add_eq_zero_left
  rw [add_right_comm]
  exact h

theorem num_shift (x : Digits m) :
    num x = 2*num (shift false x) + ((low x).toNat : R m) := by
  have h : read x = 2 * read (shift false x) + (low x).toNat := by
    rw [low_value, read_shift]
    omega
  simpa only [num,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    congrArg (fun a : ℕ => (a : R m)) h

namespace Program
variable {A : Type} [Finite A]

def run (p : Program A Bool) (x : Bus A m) : R m := num (p.eval m x)

def zeros : Program A Bool := .table fun _ => false

def unitWord : Program A Bool := (zeros.both zeros).seq (.scanL true adder)

def plus (p q : Program A Bool) := (p.both q).seq (.scanL false adder)

def minus (p : Program A Bool) :=
  ((p.seq (.table fun b => !b)).both zeros).seq (.scanL true adder)

def parityBit (p : Program A Bool) := p.seq (.scanL none latch)

def mask (p q : Program A Bool) :=
  (p.both q).seq (.table fun u => u.1 && u.2)

theorem run_zeros (x : Bus A m) : run zeros x = 0 := num_zero m

theorem run_unit (x : Bus A m) : run unitWord x = 1 := by
  change num (ripple true (fun _ : Fin m => false) (fun _ => false)) = _
  rw [num_ripple,num_zero,Bool.toNat_true,Nat.cast_one,zero_add,zero_add]

omit [Finite A] in
theorem run_plus (p q : Program A Bool) (x : Bus A m) :
    run (plus p q) x = p.run x + q.run x := by
  change num (ripple false (p.eval m x) (q.eval m x)) = _
  rw [num_ripple,Bool.toNat_false,Nat.cast_zero,add_zero]
  rfl

theorem run_minus (p : Program A Bool) (x : Bus A m) :
    run (minus p) x = -p.run x := by
  change num (ripple true (fun i => !(p.eval m x i)) (fun _ => false)) = _
  rw [num_ripple,num_zero,add_zero,Bool.toNat_true,Nat.cast_one,num_not]
  rfl

omit [Finite A] in
theorem eval_parityBit (p : Program A Bool) (x : Bus A m) :
    (parityBit p).eval m x = fun _ => low (p.eval m x) :=
  latch_spec _

omit [Finite A] in
theorem run_mask (p q : Program A Bool) (x : Bus A m) :
    run (mask (parityBit p) q) x = ((low (p.eval m x)).toNat : R m)*q.run x := by
  change num (fun i => (parityBit p).eval m x i && q.eval m x i) = _
  rw [eval_parityBit]
  cases low (p.eval m x)
  · simp only [Bool.false_and,num_zero,Bool.toNat_false,Nat.cast_zero,zero_mul]
  · simp only [Bool.true_and,Bool.toNat_true,Nat.cast_one,one_mul,run]

/-- The three tracks hold a doubled multiplicand, the remaining
multiplier, and the partial product, respectively. -/
abbrev MulState := Bool × Bool × Bool
def left : Program MulState Bool := .table (·.1)
def right : Program MulState Bool := .table (·.2.1)
def acc : Program MulState Bool := .table (·.2.2)
def mulStep : Program MulState MulState :=
  (left.plus left).both ((right.seq (.next false)).both
    (acc.plus ((right.parityBit).mask left)))

def times (p q : Program A Bool) :=
  ((p.both (q.both zeros)).seq (.loop mulStep)).seq acc

theorem left_step (x : Bus MulState m) :
    left.run (mulStep.eval m x) = 2 * left.run x := by
  change (left.plus left).run x = _
  rw [run_plus, two_mul]

theorem mul_step (x : Bus MulState m) :
    left.run (mulStep.eval m x)*right.run (mulStep.eval m x) + acc.run (mulStep.eval m x) =
      left.run x*right.run x + acc.run x := by
  rw [left_step]
  change 2 * left.run x * num (shift false (right.eval m x)) +
    (acc.plus ((right.parityBit).mask left)).run x =
    left.run x * num (right.eval m x) + acc.run x
  rw [run_plus,run_mask,num_shift (right.eval m x)]
  ring

theorem mul_invariant (x : Bus MulState m) (k : ℕ) :
    let y := steps (mulStep.eval m) k x
    left.run y = (2 : R m)^k * left.run x ∧
      left.run y * right.run y + acc.run y = left.run x * right.run x + acc.run x := by
  induction k with
  | zero => simp only [steps,pow_zero,one_mul,and_self]
  | succ k ih =>
    dsimp only at *
    refine ⟨?_, (mul_step _).trans ih.2⟩
    rw [steps,left_step,ih.1,pow_succ',mul_assoc]

theorem product (x : Bus MulState m) :
    acc.run (steps (mulStep.eval m) m x) = left.run x * right.run x + acc.run x := by
  obtain ⟨h,g⟩ := mul_invariant x m
  rwa [h,width_zero,zero_mul,zero_mul,zero_add] at g

theorem run_times (p q : Program A Bool) (x : Bus A m) :
    run (times p q) x = p.run x * q.run x := by
  change acc.run (steps (mulStep.eval m) m ((p.both (q.both zeros)).eval m x)) = _
  rw [product]
  change p.run x * q.run x + run zeros x = _
  rw [run_zeros,add_zero]

end Program
end LinearTest.Time
