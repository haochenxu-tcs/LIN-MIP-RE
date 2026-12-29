import LinearTest.TableShapes

/-! # Split charts with an outer parameter and four inner coordinates -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Matrix Finset
open scoped Classical Matrix BigOperators

inductive Outer | scalar | first (u : Axis) | pair deriving Fintype, DecidableEq

def depth : Outer → ℕ
  | .scalar => 0
  | .first _ => 1
  | .pair => 2

abbrev Coord := Fin 8 × Fin 8 × Axis

def outerCoord : (a : Outer) → Fin (depth a) → Coord
  | .scalar => Fin.elim0
  | .first u => fun _ => (0,1,u)
  | .pair => fun i => if i.val = 0 then (0,1,.x) else (0,1,.y)

def innerCoord : (b : Kind) → Fin (shape b).width → Coord
  | .scalar => Fin.elim0
  | .first u => fun _ => (4,5,u)
  | .second v => fun _ => (6,7,v)
  | .both u v => fun i => if i.val = 0 then (4,5,u) else (6,7,v)

def coefficient (c : Coord) := col c.1 c.2.1 c.2.2
def anchor (c : Coord) := pivot c.1 c.2.1 c.2.2

theorem outer_split (a : Outer) (i j : Fin (depth a)) :
    coefficient (outerCoord a j) (anchor (outerCoord a i)) = if i = j then 1 else 0 := by
  cases a with
  | scalar => exact Fin.elim0 i
  | first u => fin_cases i; fin_cases j; cases u <;> decide
  | pair => fin_cases i <;> fin_cases j <;> decide

theorem inner_split (b : Kind) (i j : Fin (shape b).width) :
    coefficient (innerCoord b j) (anchor (innerCoord b i)) = if i = j then 1 else 0 := by
  cases b with
  | scalar => exact Fin.elim0 i
  | first u | second u => fin_cases i; fin_cases j; cases u <;> decide
  | both u v => fin_cases i <;> fin_cases j <;> cases u <;> cases v <;> decide

theorem outer_small (a : Outer) (i : Fin (depth a)) :
    anchor (outerCoord a i) < 4 ∧ ∀ k, (4 : Fin 8) ≤ k → coefficient (outerCoord a i) k = 0 := by
  cases a with
  | scalar => exact Fin.elim0 i
  | first u => fin_cases i; cases u <;> decide
  | pair => fin_cases i <;> decide

theorem inner_large (b : Kind) (i : Fin (shape b).width) :
    4 ≤ anchor (innerCoord b i) ∧ ∀ k, k < (4 : Fin 8) → coefficient (innerCoord b i) k = 0 := by
  cases b with
  | scalar => exact Fin.elim0 i
  | first u | second u => fin_cases i; cases u <;> decide
  | both u v => fin_cases i <;> cases u <;> cases v <;> decide

def atCoord (a : Outer) (b : Kind) := Fin.append (outerCoord a) (innerCoord b)

theorem full_split (a : Outer) (b : Kind)
    (i j : Fin (depth a + (shape b).width)) :
    coefficient (atCoord a b j) (anchor (atCoord a b i)) = if i = j then 1 else 0 := by
  unfold atCoord
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp only [Fin.append_left,Fin.castAdd_inj,outer_split]
  · rename_i i j
    rw [Fin.append_left,Fin.append_right,if_neg (by intro h; have he := congrArg Fin.val h; simp at he; omega)]
    exact (inner_large b j).2 _ (outer_small a i).1
  · rename_i i j
    rw [Fin.append_left,Fin.append_right,if_neg (by intro h; have he := congrArg Fin.val h; simp at he; omega)]
    exact (outer_small a j).2 _ (inner_large b i).1
  · rename_i i j
    rw [Fin.append_right,Fin.append_right,inner_split]
    simp [Fin.ext_iff]

def fullShape (p : Outer × Kind) : Shape 8 :=
  fromPivot (Matrix.of fun k j => coefficient (atCoord p.1 p.2 j) k)
    (fun i => anchor (atCoord p.1 p.2 i)) (full_split p.1 p.2)

variable {M : ℕ}

def joinArg (a : Outer) (b : Kind) (x : Fin (depth a) → ZMod M)
    (y : Fin (shape b).width → ZMod M) : Fin (fullShape (a,b)).width → ZMod M :=
  Fin.append x y

def project (a : Outer) (x : Run.Pair M) : Fin (depth a) → ZMod M :=
  match a with
  | .scalar => 0
  | .first .x => unitArg x.1
  | .first .y => unitArg x.2
  | .first .s => unitArg (x.1 + x.2)
  | .pair => pairArg x.1 x.2

def last (z : Fin 8 → ZMod M) : Fin 8 → ZMod M := ![z 4,z 5,z 6,z 7,0,0,0,0]


def readCoord (z : Fin 8 → ZMod M) (c : Coord) := select z c.1 c.2.1 c.2.2

theorem outer_read (a : Outer) (z : Fin 8 → ZMod M) (i : Fin (depth a)) :
    readCoord z (outerCoord a i) = project a (z 0,z 1) i := by
  cases a with
  | scalar => exact Fin.elim0 i
  | first u => cases u <;> rfl
  | pair => fin_cases i <;> rfl

theorem inner_read (b : Kind) (z : Fin 8 → ZMod M) (i : Fin (shape b).width) :
    readCoord z (innerCoord b i) = reduced M (shape b).v (last z) i := by
  cases b with
  | scalar => exact Fin.elim0 i
  | first u => rw [first_eq]; cases u <;> rfl
  | second v => rw [second_eq]; cases v <;> rfl
  | both u v =>
    rw [both_eq]
    fin_cases i <;> cases u <;> cases v <;> rfl

theorem full_read (a : Outer) (b : Kind) (z : Fin 8 → ZMod M)
    (i : Fin (depth a + (shape b).width)) :
    reduced M (fullShape (a,b)).v z i = readCoord z (atCoord a b i) :=
  col_value z (atCoord a b i).1 (atCoord a b i).2.1 (atCoord a b i).2.2

theorem full_eq (a : Outer) (b : Kind) (z : Fin 8 → ZMod M) :
    reduced M (fullShape (a,b)).v z =
      joinArg a b (project a (z 0,z 1)) (reduced M (shape b).v (last z)) := by
  funext i
  change Fin (depth a + (shape b).width) at i
  rw [full_read]
  unfold atCoord joinArg
  induction i using Fin.addCases
  · rw [Fin.append_left,Fin.append_left,outer_read]
  · rw [Fin.append_right,Fin.append_right,inner_read]

end LinearTest.Table8
