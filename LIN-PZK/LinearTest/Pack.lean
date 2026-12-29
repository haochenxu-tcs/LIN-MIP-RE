import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exact finite packing in a positional numeral system -/
namespace LinearTest.DPRM
open Finset

def pack (n b : ℕ) (x : ℕ → ℕ) := ∑ i ∈ range n, x i * b^i
def digit (b v i : ℕ) := v / b^i % b
def ones (n b : ℕ) := pack n b (fun _ => 1)

@[simp] theorem pack_zero (b : ℕ) (x : ℕ → ℕ) : pack 0 b x = 0 := by simp [pack]

theorem pack_succ (n b : ℕ) (x : ℕ → ℕ) :
    pack (n+1) b x = pack n b x + x n * b^n := sum_range_succ _ _

theorem pack_cons (n b : ℕ) (x : ℕ → ℕ) :
    pack (n+1) b x = x 0 + b * pack n b (fun i => x (i+1)) := by
  rw [pack,pack,sum_range_succ',add_comm,pow_zero,mul_one,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

@[simp] theorem digit_zero (b v : ℕ) : digit b v 0 = v % b := by simp [digit]

theorem digit_succ (b v i : ℕ) : digit b v (i+1) = digit b (v/b) i := by
  rw [digit,digit,pow_succ',Nat.div_div_eq_div_mul]

theorem digit_lt {b : ℕ} (hb : 0 < b) (v i : ℕ) : digit b v i < b := Nat.mod_lt _ hb

theorem pack_lt {n b : ℕ} {x : ℕ → ℕ} (hb : 1 < b) (hx : ∀ i < n, x i < b) :
    pack n b x < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have hu := mul_le_mul_of_nonneg_right (show x n + 1 ≤ b from hx n (Nat.lt_succ_self _))
      (Nat.pow_pos (show 0 < b from Nat.zero_lt_of_lt hb) (n := n)).le
    rw [pack_succ,pow_succ']
    exact lt_of_lt_of_le (Nat.add_lt_add_right hl _) (by
      rw [add_comm,← Nat.succ_mul]
      exact hu)

theorem digit_pack {n b : ℕ} {x : ℕ → ℕ} (hb : 1 < b) (hx : ∀ i < n, x i < b)
    {i : ℕ} (hi : i < n) : digit b (pack n b x) i = x i := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    have h0 := hx 0 (Nat.succ_pos _)
    rw [pack_cons]
    cases i with
    | zero => rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [digit_succ,Nat.add_mul_div_left _ _ (by omega : 0 < b),Nat.div_eq_of_lt h0,zero_add]
      exact ih (x := fun j => x (j+1)) (fun j hj => hx _ (Nat.succ_lt_succ hj))
        (Nat.lt_of_succ_lt_succ hi)

theorem pack_digit {n b v : ℕ} (hb : 1 < b) (hv : v < b^n) : pack n b (digit b v) = v := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero] at hv
    rw [pack_zero]
    omega
  | succ n ih =>
    rw [pow_succ] at hv
    rw [pack_cons,digit_zero,show (fun j => digit b v (j + 1)) = digit b (v / b) from
      funext (digit_succ b v),ih ((Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr hv)]
    exact Nat.mod_add_div v b

theorem ones_mul (n : ℕ) {b : ℕ} (hb : 1 < b) : ones n b * (b-1) + 1 = b^n := by
  unfold ones
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pack_succ,pow_succ,one_mul]
    have h : (b-1) + 1 = b := by omega
    calc
      _ = pack n b (fun _ => 1) * (b - 1) + 1 + b ^ n * (b - 1) := by ring
      _ = b^n * ((b-1)+1) := by rw [ih]; ring
      _ = _ := by rw [h]

theorem ones_eq (n : ℕ) {b : ℕ} (hb : 1 < b) : ones n b = (b^n-1)/(b-1) := by
  rw [← ones_mul n hb,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega : 0 < b-1)]

theorem pack_const (n b c : ℕ) : pack n b (fun _ => c) = c * ones n b := by
  simp only [ones,pack,mul_sum,one_mul]

end LinearTest.DPRM
