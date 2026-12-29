import PZK

/-! Bit identities for binary arithmetic on least-significant-digit-first words. -/
namespace Bridge.Bits
open PZK.Binary

/-- Remove high zeroes without changing the numerical value. -/
theorem strip (w : List Bool) :
    (w.reverse.dropWhile (!·)).reverse = (val w).bits := by
  rw [← trim_eq]
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he := congrArg List.reverse ih
    rw [List.reverse_reverse] at he
    rw [List.reverse_cons,List.dropWhile_append,he,trim]
    cases trim w <;> cases a <;> simp

theorem divTwo (z : List Bool) : val z / 2 = val z.tail := by
  rw [expand z]
  cases bit z <;> simp; omega

theorem digit (z : List Bool) (j : ℕ) :
    (val z).testBit j = (z.drop j).headD false := by
  induction j generalizing z with
  | zero =>
    cases z with
    | nil => rfl
    | cons a z =>
      rw [val,Nat.testBit_zero]
      cases a <;> simp
  | succ i ih =>
    rw [← Nat.testBit_div_two,divTwo,ih]
    cases z <;> simp

theorem ofBoolList (z : List Bool) : (BitVec.ofBoolListLE z).toNat = val z := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit,BitVec.testBit_toNat,BitVec.getLsb_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD,List.headD_eq_head?_getD]

/-- One column of binary subtraction with incoming borrow. -/
def borrow (a b c : Bool) := decide (a.toNat < b.toNat + c.toNat)

def minus : ℕ → List Bool → List Bool → Bool → List Bool
  | 0, _, _, _ => []
  | n+1, x, y, c =>
    (bit x ^^ bit y ^^ c) :: minus n x.tail y.tail (borrow (bit x) (bit y) c)

private theorem subColumn (a b c : Bool) :
    (a ^^ b ^^ c).toNat + b.toNat + c.toNat =
      a.toNat + 2 * (borrow a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem minus_val (n : ℕ) (x y : List Bool) (c : Bool) (hx : x.length ≤ n) (hy : y.length ≤ n)
    (h : val y + c.toNat ≤ val x) :
    val (minus n x y c) + val y + c.toNat = val x := by
  induction n generalizing x y c with
  | zero =>
    simp only [nonpos_iff_eq_zero,List.length_eq_zero_iff] at hx hy
    subst x y
    rw [minus,val]
    rw [val] at h
    omega
  | succ n ih =>
    rw [minus,val,expand x,expand y]
    rw [expand x,expand y] at h
    have hc := subColumn (bit x) (bit y) c
    have ht : val y.tail + (borrow (bit x) (bit y) c).toNat ≤ val x.tail := by
      have hl : (bit x ^^ bit y ^^ c).toNat ≤ 1 := by
        cases (bit x ^^ bit y ^^ c) <;> decide
      omega
    have he := ih x.tail y.tail _ (by simp;omega) (by simp;omega) ht
    omega

end Bridge.Bits
