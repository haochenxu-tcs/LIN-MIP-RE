import Recovery.TimeInverse
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Fixed-width three by three matrices in the same scan model -/
namespace LinearTest.Time
open Matrix

abbrev Cell := Fin 3 → Fin 3 → Bool
abbrev Mat (m : ℕ) := Matrix (Fin 3) (Fin 3) (R m)

variable {A B : Type} {m : ℕ}

def matrix (x : Bus Cell m) : Mat m :=
  Matrix.of fun i j => num fun k => x k i j

theorem matrix_apply (x : Bus Cell m) (i j : Fin 3) :
    matrix x i j = num (fun k => x k i j) := rfl

namespace Program
variable [Finite A] [Finite B]

/-- Bundling uses the fixed dimension three, independent of the word width. -/
def triple (p : Fin 3 → Program A B) : Program A (Fin 3 → B) :=
  ((p 0).both ((p 1).both (p 2))).seq (.table fun b i =>
    if i = 0 then b.1 else if i = 1 then b.2.1 else b.2.2)

omit [Finite A] in
theorem eval_triple (p : Fin 3 → Program A B) (x : Bus A m) (i : Fin 3) (k : Fin m) :
    (triple p).eval m x k i = (p i).eval m x k := by
  fin_cases i <;> rfl

def bundle (p : Fin 3 → Fin 3 → Program A Bool) : Program A Cell :=
  triple fun i => triple (p i)

omit [Finite A] in
theorem eval_bundle (p : Fin 3 → Fin 3 → Program A Bool) (x : Bus A m) (i j : Fin 3) :
    matrix ((bundle p).eval m x) i j = (p i j).run x := by
  simp only [matrix_apply,bundle,eval_triple,run]

def coordinate (p : Program A Cell) (i j : Fin 3) : Program A Bool :=
  p.seq (.table fun c => c i j)

omit [Finite A] in
theorem run_coord (p : Program A Cell) (x : Bus A m) (i j : Fin 3) :
    (p.coordinate i j).run x = matrix (p.eval m x) i j := rfl

def dot (p q : Program A Cell) (i j : Fin 3) : Program A Bool :=
  let summand := fun k => (p.coordinate i k).times (q.coordinate k j)
  ((summand 0).plus (summand 1)).plus (summand 2)

def matMul (p q : Program A Cell) : Program A Cell := bundle (dot p q)

theorem eval_matMul (p q : Program A Cell) (x : Bus A m) :
    matrix ((p.matMul q).eval m x) = matrix (p.eval m x) * matrix (q.eval m x) := by
  ext i j
  rw [matMul,eval_bundle,Matrix.mul_apply,Fin.sum_univ_three]
  simp only [dot,run_plus,run_times,run_coord]

def term (p : Program A Cell) (i j k : Fin 3) : Program A Bool :=
  ((p.coordinate 0 i).times (p.coordinate 1 j)).times (p.coordinate 2 k)

def determinant (p : Program A Cell) : Program A Bool :=
  let pos := ((p.term 0 1 2).plus (p.term 1 2 0)).plus (p.term 2 0 1)
  let neg := ((p.term 0 2 1).plus (p.term 2 1 0)).plus (p.term 1 0 2)
  pos.plus neg.minus

theorem run_det (p : Program A Cell) (x : Bus A m) :
    p.determinant.run x = (matrix (p.eval m x)).det := by
  simp only [determinant,run_plus,run_minus,term,run_times,run_coord,Matrix.det_fin_three]
  ring

def normalized (p : Program A Cell) : Program A Cell :=
  bundle fun i j => if i = 0 then p.determinant.inverse.times (p.coordinate i j)
    else p.coordinate i j

theorem eval_normalized (p : Program A Cell) (x : Bus A m) (i j : Fin 3) :
    matrix (p.normalized.eval m x) i j =
    if i = 0 then p.determinant.inverse.run x * matrix (p.eval m x) i j
    else matrix (p.eval m x) i j := by
  rw [normalized,eval_bundle]
  split <;> simp only [run_times,run_coord]

end Program
end LinearTest.Time
