import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
## Eight base-L digits, §3.1

The digit convention is least significant first. Reconstructing the
integer gives injectivity. Equality of cardinalities then gives the
whole product distribution, including all eight uniform marginals.
-/
namespace PZK.AddressDigits
open scoped BigOperators

variable {L : ℕ} [NeZero L]

def digit {L : ℕ} [NeZero L] (j : Fin (L^8)) (i : Fin 8) : ZMod L :=
  ((j.val / L^i.val : ℕ) : ZMod L)

/-- The low digits and the remaining high part exactly reconstruct the input. -/
theorem radix (a b n : ℕ) :
    (∑ i ∈ Finset.range n, (a / b^i % b) * b^i) + (a / b^n) * b^n = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have h : a / b^(n+1) = a / b^n / b := by rw [Nat.div_div_eq_div_mul,pow_succ]
    rw [h,pow_succ]
    have he := Nat.mod_add_div (a / b^n) b
    calc
      _ = (∑ i ∈ Finset.range n, (a / b^i % b) * b^i) +
          (a / b^n % b + b * (a / b^n / b)) * b^n := by ring
      _ = a := by rw [he,ih]

theorem reconstructNat (j : Fin (L^8)) :
    (∑ i : Fin 8, (digit j i).val * L^i.val) = j.val := by
  simp only [digit,ZMod.val_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun i => (j.val / L^i % L) * L^i) 8]
  simpa only [Nat.div_eq_of_lt j.isLt,zero_mul,add_zero] using radix j.val L 8

theorem reconstructCast {R : Type*} [Semiring R] (j : Fin (L^8)) :
    (∑ i : Fin 8, ((digit j i).val : R) * (L : R)^i.val) = (j.val : R) := by
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
    congrArg (fun x : ℕ => (x : R)) (reconstructNat j)

theorem reconstructInt (j : Fin (L^8)) :
    (∑ i : Fin 8, ((digit j i).val : ℤ) * (L : ℤ)^i.val) = (j.val : ℤ) :=
  reconstructCast j

theorem reconstructRat (j : Fin (L^8)) :
    (∑ i : Fin 8, ((digit j i).val : ℚ) * (L : ℚ)^i.val) = (j.val : ℚ) :=
  reconstructCast j

theorem reconstructReal (j : Fin (L^8)) :
    (∑ i : Fin 8, ((digit j i).val : ℝ) * (L : ℝ)^i.val) = (j.val : ℝ) :=
  reconstructCast j

theorem bijective : Function.Bijective (digit (L := L)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_fin,Fintype.card_fun,ZMod.card,Fintype.card_fin]⟩
  intro i j e
  apply Fin.ext
  rw [← reconstructNat i,← reconstructNat j,e]

theorem joint (f : (Fin 8 → ZMod L) → ℝ) :
    (𝔼 j : Fin (L^8), f (digit j)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.ofBijective digit bijective) _ _ (fun _ => rfl)

/-- For a fixed coordinate, randomizing by a common additive shift of all
digits preserves the product law and makes this coordinate uniform. -/
theorem uniform (i : Fin 8) (f : ZMod L → ℝ) :
    (𝔼 j : Fin (L^8), f (digit j i)) = 𝔼 a, f a := by
  let D := Fin 8 → ZMod L
  calc
    _ = 𝔼 x : D, f (x i) := joint (fun x => f (x i))
    _ = 𝔼 _a : ZMod L, 𝔼 x : D, f (x i) := (Fintype.expect_const _).symm
    _ = 𝔼 a : ZMod L, 𝔼 x : D, f (x i + a) := by
      apply Finset.expect_congr rfl
      intro a _
      symm
      exact Fintype.expect_equiv (Equiv.addRight (fun _ : Fin 8 => a)) _ _ (fun _ => rfl)
    _ = 𝔼 x : D, 𝔼 a : ZMod L, f (x i + a) := Finset.expect_comm _ _ _
    _ = 𝔼 _x : D, 𝔼 a, f a := by
      apply Finset.expect_congr rfl
      intro x _
      exact Fintype.expect_equiv (Equiv.addLeft (x i)) _ _ (fun _ => rfl)
    _ = 𝔼 a, f a := Fintype.expect_const _


/-- A ninth digit accommodates symbol values below `2 * L^8` when `2 ≤ L`. -/
def symbolDigit {L : ℕ} [NeZero L] (s : ℕ) (i : Fin 9) : ZMod L :=
  ((s / L^i.val : ℕ) : ZMod L)

theorem symbolNat (s : ℕ) (hs : s < L^9) :
    (∑ i : Fin 9, (symbolDigit (L := L) s i).val * L^i.val) = s := by
  simp only [symbolDigit,ZMod.val_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun i => (s / L^i % L) * L^i) 9]
  simpa only [Nat.div_eq_of_lt hs,zero_mul,add_zero] using radix s L 9

theorem symbolCast {R : Type*} [Semiring R] (s : ℕ) (hs : s < L^9) :
    (∑ i : Fin 9, ((symbolDigit (L := L) s i).val : R) * (L : R)^i.val) = (s : R) := by
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
    congrArg (fun x : ℕ => (x : R)) (symbolNat s hs)

omit [NeZero L] in
theorem symbolBound (hL : 2 ≤ L) (s : ℕ) (hs : s < 2 * L^8) : s < L^9 := by
  rw [show 9 = 8+1 from rfl, pow_succ']
  exact hs.trans_le (Nat.mul_le_mul_right _ hL)

end PZK.AddressDigits
