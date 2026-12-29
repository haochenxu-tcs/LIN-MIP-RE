import ArithmeticIter

/-!
# Binary arithmetic for the stack compiler

Division tests each prospective quotient bit, most significant first.
The loop has one iteration per dividend digit. Its accumulator is a
canonical binary word no longer than the dividend. A zero divisor always
leaves the quotient at zero, as required for natural-number division.
-/

noncomputable section
namespace Bridge
open Fast
set_option maxHeartbeats 800000
set_option Elab.async false

namespace Bits

def trial (a b q d : ℕ) :=
  if b = 0 then q else if a < (q+d)*b then q else q+d

def quotient (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => trial a b (quotient a b i) (2 ^ (a.bits.length - (i+1)))

private theorem trial_eq (a b q d : ℕ) :
    trial a b q d = if a / b < q + d then q else q+d := by
  by_cases h : b = 0
  · subst b
    simp only [trial,if_true,Nat.div_zero]
    split <;> omega
  · simp only [trial,if_neg h,Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)]

/-- After i steps at most the low n-i digits remain unresolved. -/
theorem interval (a b i : ℕ) (hi : i ≤ a.bits.length) :
    quotient a b i ≤ a / b ∧ a / b < quotient a b i + 2^(a.bits.length-i) := by
  induction i with
  | zero =>
    rw [quotient,Nat.sub_zero,Nat.zero_add,Nat.size_eq_bits_len]
    exact ⟨Nat.zero_le _,(Nat.div_le_self _ _).trans_lt (Nat.lt_size_self _)⟩
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi)
    rw [show a.bits.length - i = a.bits.length - (i+1) + 1 by omega,pow_succ] at h
    rw [quotient,trial_eq]
    split <;> omega

theorem quotient_eq (a b : ℕ) : quotient a b a.bits.length = a / b := by
  have h := interval a b _ le_rfl
  rw [Nat.sub_self,pow_zero] at h
  omega

end Bits

namespace N

variable {e : Env} {a b : e.X → ℕ}

private theorem tryDigit {q d : e.X → ℕ}
    (ha : N e a) (hb : N e b) (hq : N e q) (hd : N e d) :
    N e (fun x => Bits.trial (a x) (b x) (q x) (d x)) := by
  have hz := hq.add hd
  refine (W.switch (p := fun x => b x = 0) (hb.eq (.const 0)) hq
    (W.switch (p := fun x => a x < (q x + d x)*b x) (ha.lt (hz.mul hb)) hq hz)).congr ?_
  intro x
  simp only [Bits.trial]
  split_ifs <;> rfl

theorem div (h : N e a) (k : N e b) : N e (fun x => a x / b x) := by
  let n := fun x => (a x).bits.length
  let v := fun x i => (Bits.quotient (a x) (b x) i).bits
  have cap : Space e n v := by
    refine Space.of_bound h.smallBits fun x i hi => ?_
    exact (Nat.size_eq_bits_len _).le.trans (Nat.size_le_size
      ((Bits.interval _ _ _ hi).1.trans (Nat.div_le_self _ _)))
  have hz : W e (fun x => v x 0) := W.const (Nat.bits 0)
  have step : W (cycle e n v) (fun y => v y.1 (y.2.val+1)) := by
    have hi := W.index e n v h.small
    have ht := (h.up n v).unaryLen.minus hi.succ
    have hd := (N.const 2).pow ht.bin ht.bound
    have hq : N (cycle e n v) (fun y => Bits.quotient (a y.1) (b y.1) y.2.val) :=
      W.acc e n v cap
    exact tryDigit (e := cycle e n v) (a := fun y => a y.1) (b := fun y => b y.1)
      (h.up n v) (k.up n v) hq hd
  exact (W.loop n v h.unaryLen hz cap step).congr fun _ =>
    congrArg Nat.bits (Bits.quotient_eq _ _)

theorem mod (h : N e a) (k : N e b) : N e (fun x => a x % b x) :=
  (h.sub (k.mul (h.div k))).congr fun _ => congrArg Nat.bits Nat.mod_eq_sub_mul_div.symm

end N
end Bridge
