import Recovery.TimeBinary
import LinearTest.BitTable
import LinearTest.Sampling

/-! # Explicit fair incidence coins and a fixed parity grading table -/
namespace LinearTest.Time
open Parity Game Finset
open scoped BigOperators

theorem read_bits {m : ℕ} (x : Digits m) : read x = (Flat.bitsEquiv m x).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < m
  · exact (read_bit x ⟨i,h⟩).trans (Flat.bitsEquiv_apply x ⟨i,h⟩).symm
  · have hu := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow ((read_lt x).trans_le hu),
      Nat.testBit_lt_two_pow ((Flat.bitsEquiv m x).isLt.trans_le hu)]

def column (singleton : Bool) (coin : Digits 2) : Fin 4 :=
  if singleton then 0 else ⟨read coin,read_lt coin⟩

def incident {n : ℕ} (h : n = 1 ∨ n = 4) (coin : Digits 2) : Fin n :=
  ⟨(column (decide (n = 1)) coin).val, by
    rcases h with rfl | rfl
    · simp [column]
    · exact (column _ coin).isLt⟩

theorem fair_incidence {n : ℕ} (h : n = 1 ∨ n = 4) (f : Fin n → ℝ) :
    (𝔼 a, f (incident h a)) = 𝔼 i, f i := by
  rcases h with rfl | rfl
  · have e (i : Fin 1) : f i = f 0 := congrArg f (Subsingleton.elim i 0)
    simp only [e,Fintype.expect_const]
  · apply Fintype.expect_equiv (Flat.bitsEquiv 2)
    intro a
    apply congrArg f
    apply Fin.ext
    exact read_bits a

def pad {n : ℕ} (a : Fin n → Bool) : Digits 4 :=
  fun i => if h : i.val < n then a ⟨i.val,h⟩ else false

/-- The grading table sees only two shape/sign bits, two incidence
coins, four answer slots including zero padding, and Bob's bit. -/
def grade (single rhs : Bool) (coin : Digits 2) (a : Digits 4) (b : Bool) : Bool :=
  let bit := decide (((a 0).toNat + (a 1).toNat + (a 2).toNat + (a 3).toNat) % 2 = 1)
  (bit == rhs) && (a (column single coin) == b)

theorem grade_parity (single rhs : Bool) (coin : Digits 2) (a : Digits 4) (b : Bool) :
    grade single rhs coin a b = ((parity a == rhs) && (a (column single coin) == b)) := by
  simp only [grade,parity,Fin.sum_univ_four]

theorem parity_pad {n : ℕ} (h : n = 1 ∨ n = 4) (a : Fin n → Bool) :
    parity (pad a) = parity a := by
  rcases h with rfl | rfl
  · simp [parity,pad,Fin.sum_univ_four]
  · have e : pad a = a := by
      funext i
      rw [pad,dif_pos i.isLt]
    rw [e]

theorem grade_ok {G : LCS} (r : Fin G.rows) (h : G.arity r = 1 ∨ G.arity r = 4)
    (coin : Digits 2) (a : Answer G r) (b : Bool) :
    grade (decide (G.arity r = 1)) (G.rhs r) coin (pad a) b =
      accepts (G := G) r (incident h coin) a b := by
  rw [grade_parity,parity_pad h,accepts]
  have hi : (column (decide (G.arity r = 1)) coin).val < G.arity r :=
    (incident h coin).isLt
  rw [pad,dif_pos hi]
  rfl

noncomputable section
variable {G : LCS}

def fieldPayoff (S : Strategy G) (r : Fin G.rows) (h : G.arity r = 1 ∨ G.arity r = 4)
    (coin : Digits 2) : ℝ :=
  win S.state (S.alice r) (S.bob (G.port r (incident h coin)))
    (fun a b => grade (decide (G.arity r = 1)) (G.rhs r) coin (pad a) b)

theorem row_fieldPayoff (S : Strategy G) (r : Fin G.rows) (h : G.arity r = 1 ∨ G.arity r = 4) :
    (𝔼 coin, fieldPayoff S r h coin) = rowWin S r := by
  rw [rowWin, ← fair_incidence h]
  apply expect_congr rfl
  intro c _
  have eq : (fun (a : Answer G r) b => grade (decide (G.arity r = 1)) (G.rhs r) c (pad a) b) =
      accepts (G := G) r (incident h c) := funext fun a => funext fun b => grade_ok r h c a b
  rw [fieldPayoff,eq]

end
end LinearTest.Time
