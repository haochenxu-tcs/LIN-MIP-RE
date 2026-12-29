import ArithmeticBase

/-! Bounded folds over binary digits. Intermediate words have an explicit
polynomial space bound, including during conversion to a unary counter. -/

noncomputable section
namespace Bridge
open Fast
open PZK.Binary (val val_bits)
set_option maxHeartbeats 800000
set_option Elab.async false

variable {e : Env} {a b : e.X → ℕ}

namespace Bits

def high (w : Word) (i : ℕ) := val (w.drop (w.length-i))
def next (w : Word) (i : ℕ) := (w.drop (w.length-(i+1))).headD false

@[simp] theorem high_zero (w : Word) : high w 0 = 0 := by simp [high,val]
@[simp] theorem high_full (w : Word) : high w w.length = val w := by simp [high]

theorem high_succ (w : Word) (i : ℕ) (h : i < w.length) :
    high w (i+1) = (next w i).toNat + 2 * high w i := by
  have d : w.length - (i+1) < w.length := by omega
  have q : w.length - (i+1) + 1 = w.length - i := by omega
  unfold high next
  rw [List.drop_eq_getElem_cons d,List.headD_cons,q,val]

theorem high_le (w : Word) (i : ℕ) : high w i ≤ val w := by
  suffices ∀ j, val (w.drop j) ≤ val w from this _
  intro j
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    cases w with
    | nil => simp
    | cons a w =>
      change val (w.drop j) ≤ val (a :: w)
      rw [val]
      have := ih w
      omega

theorem width_mul (m n : ℕ) : (m*n).size ≤ m.size + n.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem width_pow (m n : ℕ) : (m^n).size ≤ m.size * n + 1 := by
  have h := Nat.pow_le_pow_left (Nat.lt_size_self m).le n
  rw [← pow_mul] at h
  exact (Nat.size_le_size h).trans_eq Nat.size_pow

end Bits

theorem U.minus (h : U e a) (k : U e b) : U e (fun x => a x - b x) :=
  (h.skip k).congr fun _ => List.drop_replicate

theorem U.succ (h : U e a) : U e (fun x => a x + 1) :=
  ((W.const [true]).append h).congr fun _ => (List.replicate_succ ..).symm

/-- The next unprocessed bit, starting at the most significant end. -/
theorem W.nextBit {f : e.X → Word} (h : W e f) (v : e.X → ℕ → Word) :
    B (cycle e (fun x => (f x).length) v) (fun y => Bits.next (f y.1) y.2.val) := by
  let n := fun x => (f x).length
  have hi := W.index e n v h.small
  have hz := h.up n v
  exact (hz.skip (hz.unaryLen.minus hi.succ)).firstBit

namespace N

theorem unary (h : N e a) (s : Small e a) : U e a := by
  let n := fun x => (a x).bits.length
  let v := fun x i => Bridge.unary (Bits.high (a x).bits i)
  have cap : Space e n v := by
    refine Space.of_bound s fun x i _ => ?_
    exact (unary_length _).le.trans ((Bits.high_le _ i).trans_eq (val_bits _))
  have hz : W e (fun x => v x 0) := (W.const []).congr fun _ => by simp [v,Bridge.unary]
  have step : W (cycle e n v) (fun y => v y.1 (y.2.val+1)) := by
    have u := W.acc e n v cap
    have d := u.append u
    refine (W.chooseBit (h.nextBit v) ((W.const [true]).append d) d).congr ?_
    intro y
    dsimp only [v]
    rw [Bits.high_succ _ _ y.2.isLt]
    cases Bits.next (a y.1).bits y.2.val <;>
      simp only [Bridge.unary,two_mul,List.replicate_add,Bool.toNat_true,Bool.toNat_false,
        Bool.false_eq_true,if_false,if_true,List.replicate_one,List.replicate_zero,
        List.nil_append,List.append_assoc]
  exact (W.loop n v h.unaryLen hz cap step).congr fun _ => by simp [v,n,val_bits]

theorem mul (h : N e a) (k : N e b) : N e (fun x => a x * b x) := by
  let n := fun x => (a x).bits.length
  let v := fun x i => (Bits.high (a x).bits i * b x).bits
  have cap : Space e n v := by
    refine Space.of_bound (h.smallBits.add k.smallBits) fun x i _ => ?_
    simp only [v,Nat.size_eq_bits_len]
    exact (Bits.width_mul _ _).trans (Nat.add_le_add_right
      (Nat.size_le_size ((Bits.high_le _ i).trans_eq (val_bits _))) _)
  have hz : W e (fun x => v x 0) := (W.const []).congr fun _ => by simp [v]
  have step : W (cycle e n v) (fun y => v y.1 (y.2.val+1)) := by
    have u : N (cycle e n v) (fun y => Bits.high (a y.1).bits y.2.val * b y.1) :=
      W.acc e n v cap
    have d := u.add u
    have t : N (cycle e n v) (fun y => b y.1) := k.up n v
    refine (W.chooseBit (h.nextBit v) (t.add d) d).congr ?_
    intro y
    dsimp only [v]
    rw [Bits.high_succ _ _ y.2.isLt]
    cases Bits.next (a y.1).bits y.2.val <;>
      simp [two_mul,add_mul]
  exact (W.loop n v h.unaryLen hz cap step).congr fun _ => by simp [v,n,val_bits]

theorem pow (h : N e a) (k : N e b) (s : Small e b) : N e (fun x => a x ^ b x) := by
  let v := fun x (i : ℕ) => ((a x)^i).bits
  have cap : Space e b v := by
    refine Space.of_bound ((h.smallBits.mul s).add (.const 1)) fun x i hi => ?_
    exact (Nat.size_eq_bits_len _).le.trans ((Bits.width_pow _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _))
  have hz : W e (fun x => v x 0) := (W.const (Nat.bits 1)).congr fun _ => by simp [v]
  refine W.loop b v (k.unary s) hz cap ?_
  have u : N (cycle e b v) (fun y => (a y.1)^y.2.val) := W.acc e b v cap
  have t : N (cycle e b v) (fun y => a y.1) := h.up b v
  exact (u.mul t).congr fun _ => by simp only [v,pow_succ]

theorem testBit (h : N e a) (k : N e b) : B e (fun x => (a x).testBit (b x)) := by
  let n := fun x => (a x).bits.length
  have hn : N e n := h.unaryLen.bin
  have hc : N e (fun x => min (b x) (n x)) := by
    refine (W.switch (p := fun x => b x < n x) (k.lt hn) k hn).congr ?_
    intro x
    split
    · next h => simp only [min_eq_left h.le]
    · next h => simp only [min_eq_right (le_of_not_gt h)]
  have s : Small e (fun x => min (b x) (n x)) := h.small.below fun _ => min_le_right _ _
  refine (h.skip (hc.unary s)).firstBit.congr ?_
  intro x
  have he := Bits.digit (a x).bits (b x)
  rw [val_bits] at he
  by_cases hb : b x ≤ n x
  · simp only [he,min_eq_left hb]
  · simp only [he,min_eq_right (le_of_not_ge hb),List.drop_eq_nil_of_le (le_of_not_ge hb),
      n,List.drop_length]

end N
end Bridge
