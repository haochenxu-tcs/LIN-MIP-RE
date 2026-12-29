import LinearTest.Pack

/-!
# Parallel multiplication of packed nonnegative coordinates

Multiplication by a widely spaced second operand produces n separated
blocks, each a scalar multiple of the entire first operand. The low
digit in every block of length n+2 selects the diagonal products.
-/
namespace LinearTest.DPRM
open Finset

private theorem const_pack (a n b : ℕ) (x : ℕ → ℕ) :
    a * pack n b x = pack n b (fun i => a * x i) := by
  simp [pack, Finset.mul_sum,mul_assoc]

private theorem pack_times_scalar (n b : ℕ) (x : ℕ → ℕ) (a : ℕ) :
    pack n b x * a = pack n b (fun i => x i * a) := by
  simp [pack, Finset.sum_mul,mul_right_comm]

private theorem nested_digit {e j : ℕ} (b v i : ℕ) (hj : j < e) :
    digit b (digit (b^e) v i) j = digit b v (e*i+j) := by
  unfold digit
  rw [← pow_mul, pow_add]
  have h : b ∣ b^(e-j) := dvd_pow_self b (by omega)
  have he : b^e = b^j * b^(e-j) := by rw [← pow_add,Nat.add_sub_of_le hj.le]
  rw [he,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ h,Nat.div_div_eq_div_mul]

private theorem bit_digit (a c m i : ℕ) :
    digit (2^m) (a &&& c) i = digit (2^m) a i &&& digit (2^m) c i := by
  simp only [digit,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

private theorem mask_pack {n b m : ℕ} (v : ℕ) (hb : b = 2^m) (h : 1 < b) :
    v &&& ((b-1) * ones n (b^(n+2))) =
      pack n (b^(n+2)) (fun i => digit b v ((n+2)*i)) := by
  have hB : 1 < b^(n+2) := Nat.one_lt_pow (by omega) h
  have hle : b-1 < b^(n+2) := by
    have hbb := pow_le_pow_right₀ h.le (show 1 ≤ n+2 by omega)
    rw [pow_one] at hbb
    omega
  have hc : ∀ _i < n, b-1 < b^(n+2) := by intros; exact hle
  rw [ones,const_pack]
  simp only [mul_one]
  have ht := pack_lt (x := fun _ => b-1) hB hc
  have hd : b ∣ b^(n+2) := dvd_pow_self b (by omega)
  rw [← pack_digit hB (lt_of_le_of_lt (Nat.and_le_right (n := v)) ht)]
  unfold pack
  refine sum_congr rfl fun i hi => ?_
  have bit (a c : ℕ) : digit (b^(n+2)) (a &&& c) i =
      digit (b^(n+2)) a i &&& digit (b^(n+2)) c i := by
    rw [hb,← pow_mul,bit_digit]
  have hv (w : ℕ) : (w &&& (b-1)) = w % b := by rw [hb,Nat.and_two_pow_sub_one_eq_mod]
  erw [bit,digit_pack hB hc (mem_range.mp hi),hv]
  simp only [digit,Nat.mod_mod_of_dvd _ hd,pow_mul]

private theorem expanded_digit {n b : ℕ} {x y : ℕ → ℕ} (h : 1 < b)
    (hx : ∀ i < n, x i < b) (hy : ∀ i < n, y i < b)
    (hxy : ∀ i < n, ∀ j < n, x i * y j < b) {i : ℕ} (hi : i < n) :
    digit b (pack n b x * pack n (b^(n+1)) y) ((n+2)*i) = x i * y i := by
  have hB : 1 < b^(n+1) := Nat.one_lt_pow (by omega) h
  have ht : ∀ j < n, pack n b x * y j < b^(n+1) := by
    intro j hj
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_lt_of_lt (pack_lt h hx) (hy j hj)
  rw [const_pack,show (n+2)*i = (n+1)*i + i by ring,← nested_digit _ _ _ (by omega : i < n+1),
    digit_pack hB ht hi,pack_times_scalar]
  exact digit_pack h (fun j hj => hxy j hj i hi) hi

theorem pack_mul {k n : ℕ} {x y : ℕ → ℕ}
    (hx : ∀ i < n, x i < 2^k) (hy : ∀ i < n, y i < 2^k) :
    let b := 2^(k+k+1)
    (pack n b x * pack n (b^(n+1)) y) &&& ((b-1)*ones n (b^(n+2))) =
      pack n (b^(n+2)) (fun i => x i * y i) := by
  let b := 2^(k+k+1)
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  have ht : 2^k < b := Nat.pow_lt_pow_right (by decide) (by omega)
  have hu : 2^k * 2^k < b := by
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hxy (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) : x i * y j < b :=
    (Nat.mul_lt_mul_of_lt_of_lt (hx i hi) (hy j hj)).trans hu
  dsimp only
  rw [mask_pack _ rfl hb]
  unfold pack
  refine sum_congr rfl fun i hi => ?_
  exact congrArg (fun z => z * _) (expanded_digit hb
    (fun j hj => (hx j hj).trans ht) (fun j hj => (hy j hj).trans ht) hxy (mem_range.mp hi))

end LinearTest.DPRM
