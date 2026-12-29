import Resources

/-!
# The address length and sparse support in equation (9)

The threshold for `L = 2^k` is the integer inequality
`2*m ≤ 2^(8*k)*(8*k)`. Minimality bounds the left-hand side of
`N * log₂ N ≤ 1024*m`, including when the minimum is at the first level.
All constants below are independent of the program and input.
-/

noncomputable section
namespace PZK.Address

private theorem exists_level (m : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*m ≤ 2^(8*k) * (8*k) := by
  refine ⟨m+1, by omega, ?_⟩
  exact (show 2*m ≤ 8*(m+1) by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))

def level (m : ℕ) : ℕ := Nat.find (exists_level m)
def side (m : ℕ) : ℕ := 2 ^ level m
def count (m : ℕ) : ℕ := 2 ^ (8 * level m)

theorem first (m : ℕ) : 1 ≤ level m := (Nat.find_spec (exists_level m)).1

theorem minimal {m k : ℕ} (hk : 1 ≤ k) (ht : 2*m ≤ 2^(8*k) * (8*k)) :
    level m ≤ k := Nat.find_min' (exists_level m) ⟨hk,ht⟩

theorem count_eq (m : ℕ) : count m = side m ^ 8 := by
  rw [count, side, ← pow_mul, mul_comm (level m)]

theorem count_bound (m : ℕ) : 2 ≤ count m := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 2 > 0)
    (show 1 ≤ 8*level m by have := first m; omega)

theorem side_bound (m : ℕ) : 2 ≤ side m := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 2 > 0) (first m)

theorem enough (m : ℕ) : 2*m ≤ count m * (8 * level m) :=
  (Nat.find_spec (exists_level m)).2

theorem bits_pow (k : ℕ) : bits (2^k) = (k : ℝ) := by
  unfold bits
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem log_count (m : ℕ) : bits (count m) = ((8 * level m : ℕ) : ℝ) :=
  bits_pow _

theorem capacity (m : ℕ) : 2 * (m : ℝ) ≤ count m * bits (count m) := by
  rw [log_count]
  exact_mod_cast enough m

/-- Minimal power of two, stated using the real logarithm in the manuscript. -/
theorem least (m : ℕ) :
    2 ≤ side m ∧ 2 * (m : ℝ) ≤ (side m ^ 8 : ℕ) * bits (side m ^ 8) ∧
    ∀ k : ℕ, 2 ≤ 2^k →
      2 * (m : ℝ) ≤ ((2^k)^8 : ℕ) * bits ((2^k)^8) → side m ≤ 2^k := by
  rw [← count_eq]
  refine ⟨side_bound m, capacity m, ?_⟩
  intro k hk ht
  have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h; subst k; norm_num at hk)
  rw [← pow_mul, mul_comm k, bits_pow] at ht
  exact Nat.pow_le_pow_right (by decide) (minimal hk' (by exact_mod_cast ht))

private theorem capacity_upper_nat {m : ℕ} (hm : 2 ≤ m) :
    count m * (8 * level m) ≤ 1024*m := by
  have h := first m
  cases he : level m with
  | zero => omega
  | succ k =>
    unfold count
    rw [he]
    by_cases hk : k = 0
    · subst k
      norm_num
      omega
    · have hsmall : 2^(8*k) * (8*k) < 2*m := by
        by_contra! hle
        have := minimal (k := k) (by omega) hle
        omega
      rw [Nat.mul_succ, pow_add]
      calc
        _ ≤ 2^(8*k) * 2^8 * (2*(8*k)) := Nat.mul_le_mul_left _ (by omega)
        _ = 512 * (2^(8*k) * (8*k)) := by ring
        _ ≤ 512 * (2*m) := Nat.mul_le_mul_left _ hsmall.le
        _ = _ := by ring

theorem capacity_upper {m : ℕ} (hm : 2 ≤ m) :
    count m * bits (count m) ≤ 1024 * (m : ℝ) := by
  rw [log_count]
  exact_mod_cast capacity_upper_nat hm

private theorem log_m {m : ℕ} (hm : 2 ≤ m) :
    bits m ≤ 2 * bits (count m) := by
  have hh : m ≤ count m ^ 2 := by
    rw [sq]
    exact (show m ≤ 2*m by omega).trans ((enough m).trans
      (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)))
  have h := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num)
    (show 0 < (m : ℝ) by exact_mod_cast (show 0 < m by omega))
    (show (m:ℝ) ≤ (count m : ℝ)^2 by exact_mod_cast hh)
  rw [Real.logb_pow, Nat.cast_ofNat] at h
  exact h

theorem upper {m : ℕ} (hm : 2 ≤ m) : (count m : ℝ) ≤ 2048 * scale m := by
  have hp : 0 < bits m := zero_lt_one.trans_le (bits_one hm)
  rw [scale, ← mul_div_assoc, le_div_iff₀ hp]
  have hh := mul_le_mul_of_nonneg_left (log_m hm) (Nat.cast_nonneg (α := ℝ) (count m))
  linarith [capacity_upper hm]

private theorem lower_log {m : ℕ} (hm : 2 ≤ m) :
    bits (count m) ≤ 11 * bits m := by
  have hc : (count m : ℝ) ≤ 1024 * (m : ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (bits_one (count_bound m))).trans
      (capacity_upper hm)
  have hc' : 0 < (count m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2)
    (count_bound m))
  have h := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num) hc' hc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h10 : Real.logb 2 (1024:ℝ) = 10 := by
    rw [show (1024:ℝ) = 2^10 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (show (1:ℝ) < 2 by norm_num)]
    norm_num
  rw [Real.logb_mul (by norm_num) hm', h10] at h
  exact h.trans (by change 10 + bits m ≤ _; linarith [bits_one hm])

/-- Explicit constants for the Θ estimate of equation (9). -/
theorem estimate {m : ℕ} (hm : 2 ≤ m) :
    ((m:ℝ) / bits (m+2)) / 6 ≤ count m ∧ (count m : ℝ) ≤ 4096 * ((m:ℝ) / bits (m+2)) := by
  have hp : 0 < bits (m+2) := zero_lt_one.trans_le (bits_one (by omega))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hl : bits m ≤ bits (m+2) :=
    Real.logb_le_logb_of_le (by norm_num) hm' (by exact_mod_cast (by omega : m ≤ m+2))
  have hu : bits (m+2) ≤ 2 * bits m := by
    have h₂ : m+2 ≤ m^2 := by nlinarith
    have ht := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num)
      (show 0 < ((m+2 : ℕ):ℝ) by positivity) (show ((m+2:ℕ):ℝ) ≤ (m:ℝ)^2 by exact_mod_cast h₂)
    rw [Real.logb_pow, Nat.cast_ofNat] at ht
    exact ht
  constructor
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6), div_le_iff₀ hp]
    have hb : bits (count m) ≤ 12 * bits (m+2) := by linarith [lower_log hm]
    linarith [capacity m, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (count m))]
  · rw [← mul_div_assoc, le_div_iff₀ hp]
    have hb : bits (m+2) ≤ 4 * bits (count m) := by linarith [log_m hm]
    linarith [capacity_upper hm, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (count m))]

theorem fixed_code (e : Word) {n : ℕ} (hn : 2 ≤ n) :
    (count (n + 2 * e.length + 2) : ℝ) ≤
      2048 * (2 * (e.length : ℝ) + 3) * scale n := by
  let m := n + 2 * e.length + 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn'' : 0 < bits n := zero_lt_one.trans_le (bits_one hn)
  have hcmp : bits n ≤ bits m := Real.logb_le_logb_of_le (by norm_num) hn'
    (by exact_mod_cast (show n ≤ m by unfold m; omega))
  have hm : (m : ℝ) ≤ (2 * (e.length : ℝ) + 3) * n := by
    exact_mod_cast (show m ≤ (2 * e.length + 3) * n by unfold m; nlinarith)
  apply (upper (show 2 ≤ m by unfold m; omega)).trans
  rw [mul_assoc, scale, scale, ← mul_div_assoc (2 * _ + 3)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) hm hn'' hcmp) (by norm_num)

/-- Conversion of a support estimate in the address parameter into the
support estimate required for the sharp communication result. -/
theorem sparse_of_support {F : Family} (e : Word) {K : ℝ} (hk : 0 < K)
    (hs : ∀ x : Word, 2 ≤ x.length →
      (supp (F x) : ℝ) ≤ K * count (x.length + 2 * e.length + 2)) : Sparse F := by
  refine ⟨K * (2048 * (2 * (e.length : ℝ) + 3)), by positivity, ?_⟩
  intro x hx
  rw [mul_assoc K]
  exact (hs x hx).trans (mul_le_mul_of_nonneg_left (fixed_code e hx) hk.le)

end PZK.Address
