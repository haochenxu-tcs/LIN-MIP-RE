import LinearTest.ChartBits
import LinearTest.RunProbes
import Mathlib.Tactic.FinCases

/-! # Actual split charts used by the four-coordinate probes, in dimension eight -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Matrix Finset
open scoped Classical Matrix BigOperators

inductive Axis | x | y | s deriving Fintype, DecidableEq
inductive Kind | scalar | first (u : Axis) | second (v : Axis) | both (u v : Axis)
  deriving Fintype, DecidableEq

def col (i j : Fin 8) (u : Axis) (k : Fin 8) : ℤ :=
  match u with
  | .x => if k = i then 1 else 0
  | .y => if k = j then 1 else 0
  | .s => (if k = i then 1 else 0) + (if k = j then 1 else 0)

def pivot (i j : Fin 8) (u : Axis) := if u = .y then j else i

def fromPivot {k : ℕ} (v : Matrix (Fin 8) (Fin k) ℤ) (f : Fin k → Fin 8)
    (hf : ∀ i j, v (f i) j = if i = j then 1 else 0) : Shape 8 where
  width := k
  v := v
  w := Matrix.of fun i j => if j = f i then 1 else 0
  split := by
    ext i j
    simp [Matrix.mul_apply,ite_mul,hf,Matrix.one_apply]

def shape : Kind → Shape 8
  | .scalar => fromPivot (k := 0) 0 Fin.elim0 (fun i => Fin.elim0 i)
  | .first u => fromPivot (k := 1) (Matrix.of fun k _ => col 0 1 u k)
      (fun _ => pivot 0 1 u) (by intro i j; fin_cases i; fin_cases j; cases u <;> decide)
  | .second v => fromPivot (k := 1) (Matrix.of fun k _ => col 2 3 v k)
      (fun _ => pivot 2 3 v) (by intro i j; fin_cases i; fin_cases j; cases v <;> decide)
  | .both u v => fromPivot (k := 2)
      (Matrix.of fun k j => if j = 0 then col 0 1 u k else col 2 3 v k)
      (fun i => if i = 0 then pivot 0 1 u else pivot 2 3 v)
      (by intro i j; fin_cases i <;> fin_cases j <;> cases u <;> cases v <;> decide)

variable {M : ℕ}

def select (z : Fin 8 → ZMod M) (i j : Fin 8) : Axis → ZMod M
  | .x => z i
  | .y => z j
  | .s => z i + z j

theorem col_value (z : Fin 8 → ZMod M) (i j : Fin 8) (a : Axis) :
    (∑ k, z k * (col i j a k : ZMod M)) = select z i j a := by
  cases a <;> simp [col,select,mul_ite,mul_add,sum_add_distrib]

def unitArg (n : ZMod M) : Fin 1 → ZMod M := fun _ => n

def pairArg (n m : ZMod M) : Fin 2 → ZMod M := fun k => if k = 0 then n else m

theorem first_eq (z : Fin 8 → ZMod M) (a : Axis) :
    reduced M (shape (.first a)).v z = unitArg (select z 0 1 a) := by
  funext k
  exact col_value z _ _ _

theorem second_eq (z : Fin 8 → ZMod M) (a : Axis) :
    reduced M (shape (.second a)).v z = unitArg (select z 2 3 a) := by
  funext k
  exact col_value z _ _ _

theorem both_eq (z : Fin 8 → ZMod M) (a b : Axis) :
    reduced M (shape (.both a b)).v z = pairArg (select z 0 1 a) (select z 2 3 b) := by
  funext k
  fin_cases k
  · exact col_value z 0 1 a
  · exact col_value z 2 3 b

end LinearTest.Table8
