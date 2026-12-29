import TapeRecords
import Lookup
import Plans

/-!
# Executing the fixed block expressions on typed tape records

The high tape bits choose a typed record. Equality scans produce integer
representatives for the row and its ports. These have at most t+2 bits,
irrespective of the cardinality of the internal alphabets. A fixed lookup
and five binary computations complete the local row.
-/
namespace PZK.TapeRecord
open LinearTest Game Parity Binary Finset

section Count
variable {X : Type} [DecidableEq X] (f : ℕ → X)

/-- Instrumented form of the representative search. Each successor reads one
record and compares one name before continuing to smaller indices. -/
def measured (v : X) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => if f n = v then (n,1) else
      let q := measured v n
      (q.1,q.2+1)

theorem measured_eq (v : X) (n : ℕ) :
    (measured f v n).1 = last f v n ∧ (measured f v n).2 ≤ n := by
  induction n with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    rw [measured,last]
    split
    · exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
    · exact ⟨ih.1,Nat.succ_le_succ ih.2⟩

end Count

variable {R V : Type} [DecidableEq R] [DecidableEq V] {t : ℕ}
  (s : Bits t → TapeRecord R V)

def rowScan (j : ℕ) := measured (rowAt s) (s (coins t (j/256))).name (2^t)

def selected (j : ℕ) := coins t (rowScan s j).1

def portScan (j : ℕ) (i : Fin 4) :=
  measured (portAt s) ((s (selected s j)).label i) (4*2^t)

def operand (j : ℕ) (i : Fin 4) :=
  if i.val < (s (selected s j)).arity then (portScan s j i).1 else 0

def control (j : ℕ) : Binary.Key :=
  let a := s (selected s j)
  (⟨a.arity,Nat.lt_succ_of_le (arity_le _)⟩,a.rhs,⟨j%256,Nat.mod_lt _ (by decide)⟩)

def runField (j : ℕ) (i : Binary.Field) :=
  calcBits (rowScan s j).1.bits (fun a => (operand s j a).bits)
    (field (tableAt plans (control s j)) i)

def execute (j : ℕ) : Record :=
  let p := tableAt plans (control s j)
  ⟨val (runField s j none).out,fun i => val (runField s j (some i)).out,p.single,p.rhs⟩

omit [DecidableEq V] in
theorem rowScan_eq (j : ℕ) : (rowScan s j).1 = (rowID s (coins t (j/256))).val :=
  (measured_eq _ _ _).1

theorem portScan_eq (j : ℕ) (i : Fin 4) :
    (portScan s j i).1 = (portID s (selected s j) i).val :=
  (measured_eq _ _ _).1

theorem operand_eq (j : ℕ) :
    operand s j = fun i => if i.val < (s (coins t (rowID s (coins t (j/256))).val)).arity
      then (portID s (coins t (rowID s (coins t (j/256))).val) i).val else 0 := by
  funext i
  simp only [operand,portScan_eq,selected,rowScan_eq]

theorem execute_run (j : ℕ) : execute s j =
    (tableAt plans (control s j)).run (rowScan s j).1 (operand s j) := by
  simp only [execute,runField,calcBits_correct,val_bits]
  rfl

section Correct
variable {s} {G : LCS} (m : Models s G)

theorem Models.execute_eq (j : ℕ) : execute s j = readRow plans m.game m.four j := by
  have hk : control s j = select m.game m.four j := by
    apply Prod.ext
    · apply Fin.ext
      change (s (selected s j)).arity = (s (coins t (rowID s (coins t (j/256))).val)).arity
      rw [selected,rowScan_eq]
    · apply Prod.ext
      · change (s (selected s j)).rhs = (s (coins t (rowID s (coins t (j/256))).val)).rhs
        rw [selected,rowScan_eq]
      · rfl
  have hc : operand s j = columns m.game (source m.game j) := by
    rw [operand_eq]
    funext i
    unfold columns
    change (if i.val < m.game.arity (source m.game j) then
      (portID s (coins t (rowID s (coins t (j/256))).val) i).val else 0) = _
    by_cases hi : i.val < m.game.arity (source m.game j)
    · rw [dif_pos hi,if_pos hi]
      change _ = (portID s (coins t (rowID s (coins t (j/256))).val) (col i.val)).val
      rw [col_val]
    · rw [dif_neg hi,if_neg hi]
  rw [execute_run,hk,hc,rowScan_eq]
  rfl

end Correct

/-- Two initial reads, then a search for the row and each of the four
labels. An unused label may be scanned and discarded. -/
def accesses (j : ℕ) :=
  2 + (rowScan s j).2 + ∑ i, (portScan s j i).2

theorem accesses_le (j : ℕ) : accesses s j ≤ 2 + 17 * 2^t := by
  have hr : (rowScan s j).2 ≤ 2^t := (measured_eq _ _ _).2
  have hp (i : Fin 4) : (portScan s j i).2 ≤ 4 * 2^t := (measured_eq _ _ _).2
  have hs : (∑ i, (portScan s j i).2) ≤ 4 * (4 * 2^t) := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ (fun i _ => hp i)
  unfold accesses
  omega

/-- c pays for a source record call and the equality test on its result.
The allowance for bookkeeping covers the unary counter and copying the
local tape, including the eight-bit selector. -/
def readCost (N c : ℕ) := c + 32 * (4*N+1)

def runtime (c j : ℕ) :=
  accesses s j * readCost (2^t) c + (1 + ∑ i, (runField s j i).ticks)

/-- A common budget for the local cost and the lengths of the fields,
valid for all tape indices, even when high irrelevant bits are present. -/
def localBudget (t c : ℕ) :=
  (2 + 17 * 2^t) * readCost (2^t) c + budgetCoeff plans * (t+2)^2

theorem costed (c j : ℕ) :
    runtime s c j ≤ localBudget t c ∧
    (execute s j).name.size ≤ budgetCoeff plans * (t+2) ∧
    ∀ i, ((execute s j).label i).size ≤ budgetCoeff plans * (t+2) := by
  have hr : (rowScan s j).1.size ≤ t+2 := by
    rw [rowScan_eq]
    exact (Nat.size_le.mpr (rowID _ _).isLt).trans (Nat.le_add_right _ _)
  have hp (i : Fin 4) : (operand s j i).size ≤ t+2 := by
    rw [operand,portScan_eq]
    split
    · apply Nat.size_le.mpr
      rw [pow_add,show (2:ℕ)^2 = 4 from rfl,mul_comm (2^t) 4]
      exact (portID _ _ _).isLt
    · simp
  have h := plan_cost plans (control s j) _ _ (Nat.succ_pos _) hr hp
  rw [execute_run]
  exact ⟨Nat.add_le_add (Nat.mul_le_mul_right _ (accesses_le s j)) h.1,
    h.2 none,fun i => h.2 (some i)⟩

end PZK.TapeRecord
