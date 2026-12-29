import MaskCompute
import PlaceRuntime

/-!
## Running the arithmetic sampler

The arithmetic model charges an instruction its squared peak register
length (see InputWork). We also account for the input tape scan, control
registers, a sequential scan of the fixed instruction table, construction
of the keyed mask words, and conversion of every address register to its
matrix. The table contains no program-dependent entries. We use the same
table and the same cost constants for all the groups and all auxiliary
alphabets. Evaluation of a mask never calls an acceptance predicate.
-/
noncomputable section
namespace PZK.Input.Index.MaskRuntime
open LinearTest Parity Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option Elab.async false

variable (w : Instance)

/-- An absent position denotes the identity. Even this case is charged a
full matrix calculation, using the zero position. -/
def matrix (x : Option (Pos w)) : Group w × ℕ :=
  let e := placeRun w (x.getD 0)
  (if x.isSome then e.1 else 1,e.2)

theorem matrix_eq (x : Option (Pos w)) : (matrix w x).1 = x.elim 1 (place w) := by
  cases x with
  | none => rfl
  | some j => exact placeRun_eq _ _

/-- One record stores the index, the arity and decision bit, and for
each port its shift word, key, slot number and pattern bit. -/
def rowSize (r : Row Slot) : ℕ :=
  8 + width * 101 + ∑ i, (4 + (r.words i).length)

local instance : Fintype template.Token := template.finite_token

/-- Space for all records and the fixed finite alphabets, measured
conservatively by their cardinalities. Scanning the entire table also
covers the lengths of the selected words. -/
def fixed : ℕ :=
  1 + 101*width + Fintype.card Slot + Fintype.card (IndexedTape.Key Key) +
    Fintype.card (Draw.Ground 8) +
    (table.map (fun r => rowSize r.2)).sum

/-- A linear scan reads and compares all bits and copies the matching
row. The two passes over each word insert a matrix letter and its inverse
around the selected bit key. The allowance includes 9 matrix registers
per copy, tags and counters. The variable tape is read by the recurrence
`number (n+1) b = b[0] + 2 * number n tail`. Every intermediate value
has at most the tape length in bits by `AddressDigits.number_lt`.
The matrix entries have modulus at most 4096 (m+1). -/
def control : ℕ :=
  let cells := 1 + fixed + random w
  256 * cells * (cells + 4096*(w.m+1))^2

def controlC : ℕ := 256 * (fixed+14) * (fixed+4110)^2

theorem control_le : control w ≤ controlC * (w.m+1)^4 := by
  have ht : random w ≤ 13*(w.m+1) := by
    unfold random
    have := level_upper w.m
    omega
  have hf : fixed ≤ fixed * (w.m+1) := Nat.le_mul_of_pos_right _ (by omega)
  have h : 1 + fixed + random w ≤ (fixed + 14)*(w.m+1) := by rw [add_mul]; omega
  have h' : 1 + fixed + random w + 4096*(w.m+1) ≤ (fixed+4110)*(w.m+1) := by
    rw [add_mul]; omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 256 h) (Nat.pow_le_pow_left h' 2)).trans
  apply le_trans _ (Nat.mul_le_mul_left controlC (Nat.pow_le_pow_right
    (show w.m+1 > 0 by omega) (show 3 ≤ 4 by decide)))
  unfold controlC
  exact le_of_eq (by ring)

/-- Arithmetic registers, a fixed lookup, simultaneous address
substitution, and the total charge. -/
def run (H : Type) (p : ℕ) (z : Tape w) :
    Test (IndexedTape.Letter Key (Group w) H) × ℕ :=
  let data := prepare w z
  let addresses := fun i => matrix w (data.2 i)
  (emit w H p (lookup data.1) (fun i => (addresses i).1),
   control w + arithmetic w z + ∑ i, (addresses i).2)

theorem run_eq (H : Type) (p : ℕ) (z : Tape w) :
    (run w H p z).1 = masks w H p z := by
  simp only [run,matrix_eq]
  exact prepare_eq w z H p

theorem run_le : ∃ C d : ℕ, ∀ (w : Instance) (H : Type) (p : ℕ) (z : Tape w),
    (run w H p z).2 ≤ C * (w.m+1)^d := by
  obtain ⟨C,d,h⟩ := placeRun_le
  refine ⟨controlC + arithmeticC + Fintype.card Slot*C,max 4 d,fun w H p z => ?_⟩
  have h₁ : (w.m+1)^4 ≤ (w.m+1)^(max 4 d) :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h₂ : (w.m+1)^d ≤ (w.m+1)^(max 4 d) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h₃ : (∑ i, (matrix w ((prepare w z).2 i)).2) ≤
      Fintype.card Slot * C * (w.m+1)^d := by
    refine (sum_le_sum (s:=univ) (fun i _ =>
      h w (((prepare w z).2 i).getD 0))).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,mul_assoc]
  rw [add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add
    ((control_le w).trans (Nat.mul_le_mul_left _ h₁))
    ((arithmetic_le w z).trans (Nat.mul_le_mul_left _ h₁)))
    (h₃.trans (Nat.mul_le_mul_left _ h₂))

end PZK.Input.Index.MaskRuntime
