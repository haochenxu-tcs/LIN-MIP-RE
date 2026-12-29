import ArithmeticBits
import Words

/-! Finite transducers for binary addition, subtraction and comparison. -/

noncomputable section
namespace Bridge
open Fast
namespace Bits
open PZK.Binary
set_option maxHeartbeats 600000

private theorem unfold_zip {S : Type} (s : S) (p : S → Option Bool → Option Bool → S × Option Bool)
    {x y : Word} {n : ℕ} (h : max x.length y.length = n+1) :
    zipScan s p x y =
      (p s x.head? y.head?).2.toList ++ zipScan (p s x.head? y.head?).1 p x.tail y.tail := by
  cases x <;> cases y
  · simp at h
  all_goals rw [zipScan]; rfl

private theorem tail_len {x y : Word} {n : ℕ} (h : max x.length y.length = n+1) :
    max x.tail.length y.tail.length = n := by
  simp only [List.length_tail]
  omega

private theorem digit_head (w : Word) : w.head?.getD false = bit w := by cases w <;> rfl

private def cOut (a b c : Bool) := (a && b) || (a && c) || (b && c)

private theorem full_column (a b c : Bool) :
    (a ^^ b ^^ c).toNat + 2 * (cOut a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

def sumStep (c : Bool) (u v : Option Bool) : Bool × Option Bool :=
  (cOut (u.getD false) (v.getD false) c, some (u.getD false ^^ v.getD false ^^ c))

private theorem sum_val (x y : Word) (c : Bool) (n : ℕ)
    (hn : max x.length y.length = n) (h : val x + val y + c.toNat < 2^n) :
    val (zipScan c sumStep x y) = val x + val y + c.toNat := by
  induction n generalizing x y c with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    rw [zipScan,val]
    rw [pow_zero] at h
    omega
  | succ n ih =>
    rw [unfold_zip c sumStep hn]
    simp only [sumStep,digit_head,Option.toList_some,List.cons_append,List.nil_append,val]
    rw [expand x,expand y]
    rw [expand x,expand y,pow_succ] at h
    have hc := full_column (bit x) (bit y) c
    have ht : val x.tail + val y.tail + (cOut (bit x) (bit y) c).toNat < 2^n := by omega
    rw [ih _ _ _ (tail_len hn) ht]
    omega

private theorem pad_val (x : Word) : val (x ++ [false]) = val x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [List.cons_append,val,ih,val]

theorem plus (x y : Word) :
    val (zipScan false sumStep (x ++ [false]) (y ++ [false])) = val x + val y := by
  have h := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide)
    (le_max_left x.length y.length)
  have k := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide)
    (le_max_right x.length y.length)
  rw [sum_val _ _ _ (max x.length y.length + 1) (by simp)]
  · simp [pad_val]
  · rw [pad_val,pad_val,pow_succ]
    have := val_lt x
    have := val_lt y
    simp only [Bool.toNat_false]
    omega

def diffStep (c : Bool) (u v : Option Bool) : Bool × Option Bool :=
  (borrow (u.getD false) (v.getD false) c, some (u.getD false ^^ v.getD false ^^ c))

theorem diff_word (x y : Word) (c : Bool) (n : ℕ) (h : max x.length y.length = n) :
    zipScan c diffStep x y = minus n x y c := by
  induction n generalizing x y c with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    rw [zipScan,minus]
  | succ n ih =>
    rw [unfold_zip c diffStep h,ih _ _ _ (tail_len h)]
    simp only [diffStep,digit_head,Option.toList_some,List.cons_append,List.nil_append,minus]

theorem diff_val (x y : Word) (h : val y ≤ val x) :
    val (zipScan false diffStep x y) = val x - val y := by
  rw [diff_word _ _ _ _ rfl]
  have := minus_val _ x y false (le_max_left _ _) (le_max_right _ _) (by simpa)
  simp only [Bool.toNat_false] at this
  omega

def cmpStep (c : Bool) (u v : Option Bool) : Bool × Option Bool :=
  let b := if u.getD false = v.getD false then c else v.getD false
  (b,some b)

private theorem last_head (a b : Bool) (z : Word) :
    (a :: b :: z).reverse.headD false = (b :: z).reverse.headD false := by
  simp only [List.reverse_cons,List.append_assoc]
  cases z.reverse <;> rfl

private theorem cmp_word (x y : Word) (c : Bool) (n : ℕ) (h : max x.length y.length = n) :
    (c :: zipScan c cmpStep x y).reverse.headD false = compareLoop n x y c := by
  induction n generalizing x y c with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    rw [zipScan,compareLoop]
    rfl
  | succ n ih =>
    rw [unfold_zip c cmpStep h]
    simp only [cmpStep,digit_head,Option.toList_some,List.cons_append,List.nil_append]
    rw [last_head,ih _ _ _ (tail_len h),compareLoop]

theorem cmp (x y : Word) :
    (false :: zipScan false cmpStep x y).reverse.headD false = decide (val x < val y) := by
  rw [cmp_word _ _ _ _ rfl]
  exact Bool.eq_iff_iff.mpr ((less_spec x y).trans decide_eq_true_iff.symm)

def headStep (seen : Bool) (u _v : Option Bool) : Bool × Option Bool :=
  (true,if seen then none else some (u.getD false))

theorem head_scan (z : Word) : zipScan false headStep z [false] = [z.headD false] := by
  have h (w : Word) : zipScan true headStep w [] = [] := by
    induction w <;> simp_all [zipScan,headStep]
  cases z
  · rw [zipScan,zipScan]
    rfl
  · rw [zipScan]
    simp only [headStep,Bool.false_eq_true,if_false,Option.getD_some,Option.toList_some,h]
    rfl

def stripStep (seen : Bool) (u _v : Option Bool) : Bool × Option Bool :=
  let s := seen || u.getD false
  (s,if s then u else none)

theorem strip_scan (z : Word) : zipScan false stripStep z [] = z.dropWhile (!·) := by
  have h (w : Word) : zipScan true stripStep w [] = w := by
    induction w with
    | nil => rw [zipScan]
    | cons a w ih => simp [zipScan,stripStep,ih]
  induction z with
  | nil => rw [zipScan]; rfl
  | cons a z ih => cases a <;> simp [zipScan,stripStep,h,ih]

def skipStep (_ : Unit) (u v : Option Bool) : Unit × Option Bool :=
  ((),if v.isSome then none else u)

theorem skip_scan (z : Word) (n : ℕ) : zipScan () skipStep z (unary n) = z.drop n := by
  unfold unary
  induction n generalizing z with
  | zero =>
    induction z with
    | nil => rw [List.replicate_zero,zipScan]; rfl
    | cons a z ih => simp_all [zipScan,skipStep]
  | succ n ih =>
    rw [List.replicate_succ]
    cases z <;> simp [zipScan,skipStep,ih]

def lenStep (_ : Unit) (_u _v : Option Bool) : Unit × Option Bool := ((),some true)

theorem len_scan (z : Word) : zipScan () lenStep z [] = unary z.length := by
  unfold unary
  induction z with
  | nil => rw [zipScan]; rfl
  | cons a z ih => simp [zipScan,lenStep,ih,List.replicate_succ]

end Bits
end Bridge
