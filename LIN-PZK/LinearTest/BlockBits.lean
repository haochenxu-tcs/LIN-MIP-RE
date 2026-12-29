import LinearTest.DiophBound

/-!
# Binary support of a list of packed digits

For a power-of-two radix, a repeated mask of low bits simultaneously
enforces the list length and an independent upper bound on each digit.
-/
namespace LinearTest.DPRM

theorem testBit_digit {m : ℕ} (v i j : ℕ) (hj : j < m) :
    (digit (2^m) v i).testBit j = v.testBit (m*i+j) := by
  rw [digit,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,add_comm j]
  simp [hj]

theorem lt_pow_iff_bit {x k : ℕ} :
    x < 2^k ↔ ∀ i, x.testBit i = true → i < k := by
  constructor
  · intro h i hi
    by_contra! hn
    have he := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hn))
    rw [hi] at he
    contradiction
  · intro h
    have he : x = x % 2^k := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : x.testBit i = true
      · simp [hi,h i hi]
      · simp [hi]
    exact he.le.trans_lt (Nat.mod_lt _ (by positivity))

theorem bitsLE_mask {x k : ℕ} : BitsLE x (2^k - 1) ↔ x < 2^k := by
  simp only [BitsLE, Nat.testBit_two_pow_sub_one,decide_eq_true_eq,lt_pow_iff_bit]

theorem bitsLE_blocks {n m x y : ℕ} (hm : 0 < m) (hy : y < (2^m)^n) :
    BitsLE x y ↔ x < (2^m)^n ∧
      ∀ i < n, BitsLE (digit (2^m) x i) (digit (2^m) y i) := by
  rw [← pow_mul] at hy ⊢
  constructor
  · intro h
    refine ⟨lt_pow_iff_bit.mpr (fun t ht => lt_pow_iff_bit.mp hy t (h t ht)),?_⟩
    intro i _ j hj
    have hlt := lt_pow_iff_bit.mp (digit_lt (by positivity : 0 < 2^m) x i) j hj
    rw [testBit_digit _ _ _ hlt] at hj ⊢
    exact h _ hj
  · rintro ⟨hx,h⟩ t ht
    have hlt := lt_pow_iff_bit.mp hx t ht
    have hi : t/m < n := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm])
    have hj := Nat.mod_lt t hm
    have he : m*(t/m) + t%m = t := by rw [add_comm,Nat.mod_add_div]
    have hv := h _ hi (t%m)
    rw [testBit_digit _ _ _ hj,testBit_digit _ _ _ hj,he] at hv
    exact hv ht

theorem fits_iff {n b c v m k : ℕ} (hb : b = 2^m) (hc : c = 2^k) (hm : 0 < m)
    (hcb : c ≤ b) :
    Fits n b c v ↔ v < b^n ∧ ∀ i < n, digit b v i < c := by
  subst b c
  have hbase : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) hm.ne'
  have hx : ∀ _ : ℕ, (2:ℕ)^k - 1 < 2^m := by
    intro i
    have h : 0 < (2:ℕ)^k := by positivity
    omega
  have hh := fun i (_ : i < n) => hx i
  rw [Fits,← pack_const,bitsLE_blocks hm (pack_lt hbase hh)]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  rw [digit_pack hbase hh hi,bitsLE_mask]

end LinearTest.DPRM
