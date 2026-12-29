import LinearTest.BitsLE
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Bitwise

/-!
# Diophantine binomial coefficients and binary support relations

A carry-free binomial expansion recovers the entire row of Pascal's
triangle in a single power. Lucas's theorem at 2 then expresses inclusion
of binary supports by a Diophantine condition on a single coefficient.
-/

namespace LinearTest.DPRM
open Finset Dioph
variable {α : Type} {f g : (α → ℕ) → ℕ}

private theorem digit_step (B n : ℕ) (c : ℕ → ℕ) :
    (∑ i ∈ range (n + 1), B ^ i * c i) =
      c 0 + B * ∑ i ∈ range n, B ^ i * c (i + 1) := by
  rw [sum_range_succ', add_comm, pow_zero, one_mul, mul_sum]
  simp only [pow_succ', mul_assoc]

/-- Digit extraction, including indices beyond the end of the finite sum. -/
theorem digit_sum {B : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (hc : ∀ i, c i < B)
    (n k : ℕ) :
    (∑ i ∈ range n, B ^ i * c i) / B ^ k % B = if k < n then c k else 0 := by
  induction k generalizing n c with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [digit_step, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0),
        if_pos (Nat.zero_lt_succ _)]
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [digit_step, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hc 0), zero_add]
      simp only [Nat.succ_lt_succ_iff]
      exact ih (fun i => c (i+1)) (fun i => hc (i+1)) n

/-- The k-th digit of the row encoded in base 2^(n+1). -/
theorem choose_digit (n k : ℕ) :
    ((2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k) % (2 ^ (n + 1)) = n.choose k := by
  have hc (i : ℕ) : n.choose i < 2 ^ (n + 1) := by
    cases n with
    | zero =>
      cases i <;> simp
    | succ n =>
      exact (Nat.choose_le_two_pow _ _ (Nat.succ_pos _)).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  rw [add_pow]
  simp only [one_pow, mul_one, Nat.cast_id]
  rw [digit_sum (pow_pos (by decide) _) _ hc]
  split
  · rfl
  · rename_i h
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem choose_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.choose (f v) (g v) := by
  have db := pow_dioph (const_dioph 2) (add_dioph df (const_dioph 1))
  have dd := mod_dioph (div_dioph (pow_dioph (add_dioph db (const_dioph 1)) df)
      (pow_dioph db dg)) db
  simpa only [Function.const_apply, choose_digit] using dd

private theorem binary_choose_digit (x y i : ℕ) :
    (y / 2 ^ i % 2).choose (x / 2 ^ i % 2) =
      if (x.testBit i = true → y.testBit i = true) then 1 else 0 := by
  simp only [Nat.testBit_to_div_mod, decide_eq_true_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with hy | hy <;>
      rw [hx, hy] <;> decide

/-- Binary inclusion is precisely oddness of the coefficient with the
smaller support in the lower argument. -/
theorem bits_iff_choose (x y : ℕ) : BitsLE x y ↔ y.choose x % 2 = 1 := by
  let a := max x y
  have hx : x < 2 ^ a := (le_max_left x y).trans_lt Nat.lt_two_pow_self
  have hy : y < 2 ^ a := (le_max_right x y).trans_lt Nat.lt_two_pow_self
  have hm : y.choose x % 2 =
      (∏ i ∈ range a, (y / 2 ^ i % 2).choose (x / 2 ^ i % 2)) % 2 :=
    Choose.lucas_theorem_nat hy hx
  rw [hm]
  simp_rw [binary_choose_digit]
  constructor
  · intro h
    rw [prod_eq_one (fun i _ => if_pos (h i))]
    rfl
  · intro h i hi
    have ha : i < a := by
      by_contra! hia
      exact not_le_of_gt hx ((Nat.pow_le_pow_right (by decide) hia).trans (Nat.testBit_implies_ge hi))
    by_contra hn
    have hni : ¬ (x.testBit i = true → y.testBit i = true) := fun hh => hn (hh hi)
    rw [prod_eq_zero (mem_range.mpr ha) (if_neg hni)] at h
    contradiction

theorem bits_dioph (df : DiophFn f) (dg : DiophFn g) :
    Dioph fun v => BitsLE (f v) (g v) := by
  apply Dioph.ext (eq_dioph (mod_dioph (choose_dioph dg df) (const_dioph 2)) (const_dioph 1))
  exact fun v => (bits_iff_choose (f v) (g v)).symm

/-- Subtracting an included support is borrow-free. -/
theorem BitsLE.testBit_sub {x y : ℕ} (h : BitsLE x y) (i : ℕ) :
    (y - x).testBit i = (y.testBit i && !x.testBit i) := by
  induction i generalizing x y with
  | zero =>
    have h₀ : x % 2 = 1 → y % 2 = 1 := by simpa only [Nat.testBit_zero, decide_eq_true_eq] using h 0
    have hle := Nat.le_of_testBit h
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_zero, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega
  | succ i ih =>
    have h₀ : x % 2 = 1 → y % 2 = 1 := by simpa only [Nat.testBit_zero, decide_eq_true_eq] using h 0
    have he : (y - x) / 2 = y / 2 - x / 2 := by omega
    rw [Nat.testBit_succ, he, Nat.testBit_succ y, Nat.testBit_succ x]
    apply ih
    intro j
    rw [Nat.testBit_div_two, Nat.testBit_div_two]
    exact h _

/-- Include the output in both inputs and put the unused bits of the
first input in the bounded binary complement of the second. -/
theorem and_eq_iff_bits (x y z : ℕ) :
    x &&& y = z ↔ BitsLE z x ∧ BitsLE z y ∧ BitsLE (x - z) (2 ^ (x + y) - (y + 1)) := by
  have hx : x < 2 ^ (x + y) := (Nat.le_add_right x y).trans_lt Nat.lt_two_pow_self
  have hy : y < 2 ^ (x + y) := (Nat.le_add_left y x).trans_lt Nat.lt_two_pow_self
  constructor
  · rintro rfl
    have hl : BitsLE (x &&& y) x := by
      intro i
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact And.left
    refine ⟨hl, ?_, ?_⟩
    · intro i
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact And.right
    · intro i hi
      rw [hl.testBit_sub, Nat.testBit_and, Bool.and_eq_true] at hi
      have hn : i < x + y := by
        by_contra! h
        exact not_le_of_gt hx ((Nat.pow_le_pow_right (by decide) h).trans
          (Nat.testBit_implies_ge hi.1))
      rw [Nat.testBit_two_pow_sub_succ hy, Bool.and_eq_true]
      exact ⟨decide_eq_true hn, by simpa only [hi.1, Bool.true_and] using hi.2⟩
  · rintro ⟨hl,hr,hd⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    refine ⟨fun h => ?_, fun h => ⟨hl i h, hr i h⟩⟩
    by_contra hz
    have he := hd i (by simp [hl.testBit_sub, h.1, hz])
    simp [Nat.testBit_two_pow_sub_succ hy, h.2] at he

theorem land_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => f v &&& g v := by
  have dx := reindex_diophFn some df
  have dy := reindex_diophFn some dg
  have dz := proj_dioph (none : Option α)
  have dc := sub_dioph (pow_dioph (const_dioph 2) (add_dioph dx dy))
    (add_dioph dy (const_dioph 1))
  unfold DiophFn
  apply Dioph.ext ((bits_dioph dz dx).inter
    ((bits_dioph dz dy).inter (bits_dioph (sub_dioph dx dz) dc)))
  exact fun v => (and_eq_iff_bits (f (v ∘ some)) (g (v ∘ some)) (v none)).symm

end LinearTest.DPRM
