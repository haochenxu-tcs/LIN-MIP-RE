import Recovery.TData

/-! # Matrices and witnesses for orbits of signed permutations

The six permutations and eight sign patterns act by simultaneous
relabeling of rows and columns and changes of signs. Products in this
file have three terms per entry. We check an equality of matrices
for every entry, so no classification of the orbits is assumed. -/
namespace LinearTest.Kazhdan
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev N := Fin 3
abbrev Raw := N → N → Int
abbrev Idx := N × N × Bool

def delta (i j : N) : Int := if i=j then 1 else 0
def sgn (s : Bool) : Int := if s then 1 else -1

def basic (c : Idx) : Raw := fun i j =>
  delta i j + if c.1 = i ∧ c.2.1 = j then sgn c.2.2 else 0

def det (x : Raw) :=
  x 0 0 * x 1 1 * x 2 2 - x 0 0 * x 1 2 * x 2 1 -
  x 0 1 * x 1 0 * x 2 2 + x 0 1 * x 1 2 * x 2 0 +
  x 0 2 * x 1 0 * x 2 1 - x 0 2 * x 1 1 * x 2 0

abbrev RawG := {x : Raw // det x = 1}

def unity : RawG := ⟨delta, by decide⟩

abbrev Sym := {x : (N → N) × (N → Bool) // ∀ i j, x.1 i = x.1 j → i = j}

def neutral : Sym := ⟨(id,fun _ => true), by intro i j h; exact h⟩

def transform (a : Sym) (x : Raw) : Raw := fun i j =>
  sgn (a.val.2 i) * sgn (a.val.2 j) * x (a.val.1 i) (a.val.1 j)

def times (x y : Raw) : Raw := fun i j =>
  x i 0 * y 0 j + x i 1 * y 1 j + x i 2 * y 2 j

def allOf (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allOf f n

def same (x y : Raw) := decide (
  x 0 0 = y 0 0 ∧ x 0 1 = y 0 1 ∧ x 0 2 = y 0 2 ∧
  x 1 0 = y 1 0 ∧ x 1 1 = y 1 1 ∧ x 1 2 = y 1 2 ∧
  x 2 0 = y 2 0 ∧ x 2 1 = y 2 1 ∧ x 2 2 = y 2 2)

def tri {A : Type} (x y z : A) (i : N) : A :=
  match i.val with | 0 => x | 1 => y | _ => z

def mat (a b c d e f g h i : Int) : Raw :=
  tri (tri a b c) (tri d e f) (tri g h i)

def symmetry (i : Nat) : Sym :=
  ([
    ⟨(tri 0 1 2,tri true true true), by decide⟩,
    ⟨(tri 0 1 2,tri true true false), by decide⟩,
    ⟨(tri 0 1 2,tri true false true), by decide⟩,
    ⟨(tri 0 1 2,tri true false false), by decide⟩,
    ⟨(tri 0 2 1,tri true true true), by decide⟩,
    ⟨(tri 0 2 1,tri true false true), by decide⟩,
    ⟨(tri 0 2 1,tri true true false), by decide⟩,
    ⟨(tri 0 2 1,tri true false false), by decide⟩,
    ⟨(tri 1 0 2,tri true true true), by decide⟩,
    ⟨(tri 1 0 2,tri true true false), by decide⟩,
    ⟨(tri 1 0 2,tri false true true), by decide⟩,
    ⟨(tri 1 0 2,tri false true false), by decide⟩,
    ⟨(tri 1 2 0,tri true true true), by decide⟩,
    ⟨(tri 1 2 0,tri true false true), by decide⟩,
    ⟨(tri 1 2 0,tri false true true), by decide⟩,
    ⟨(tri 1 2 0,tri false false true), by decide⟩,
    ⟨(tri 2 0 1,tri true true true), by decide⟩,
    ⟨(tri 2 0 1,tri false true true), by decide⟩,
    ⟨(tri 2 0 1,tri true true false), by decide⟩,
    ⟨(tri 2 0 1,tri false true false), by decide⟩,
    ⟨(tri 2 1 0,tri true true true), by decide⟩,
    ⟨(tri 2 1 0,tri false true true), by decide⟩,
    ⟨(tri 2 1 0,tri true false true), by decide⟩,
    ⟨(tri 2 1 0,tri false false true), by decide⟩] : List (Sym)).getD i neutral


def index (i : Nat) : Idx :=
  ([
    (0,1,true),
    (0,1,false),
    (0,2,true),
    (0,2,false),
    (1,0,true),
    (1,0,false),
    (1,2,true),
    (1,2,false),
    (2,0,true),
    (2,0,false),
    (2,1,true),
    (2,1,false)] : List (Idx)).getD i (0,1,true)


def rep (i : Nat) : RawG :=
  ([
    ⟨mat 1 0 0 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 1 0 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 2 0 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 1 1 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 2 1 0 1 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 0 1 0 (-1) 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 1 1 0 1 1 0 0 1, by decide +kernel⟩,
    ⟨mat 1 1 0 0 1 0 0 1 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 1 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-2) (-2) 0 1 1 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 0 0 1 0 1 0 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 0 0 1 0 0 1 1, by decide +kernel⟩,
    ⟨mat 0 (-1) 1 1 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 2 (-1) 1 (-1) 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-1) 2 0 1 (-1) 0 0 1, by decide +kernel⟩,
    ⟨mat 0 (-1) 0 1 1 0 1 0 1, by decide +kernel⟩,
    ⟨mat 0 (-1) 0 1 1 0 0 1 1, by decide +kernel⟩,
    ⟨mat 2 (-1) 0 (-1) 1 0 1 0 1, by decide +kernel⟩,
    ⟨mat 2 (-1) 0 (-1) 1 0 0 1 1, by decide +kernel⟩,
    ⟨mat 1 (-2) (-1) 0 1 1 0 0 1, by decide +kernel⟩,
    ⟨mat 0 (-1) (-1) 1 1 1 1 0 1, by decide +kernel⟩,
    ⟨mat 2 (-1) (-1) (-1) 1 1 (-1) 0 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 0 0 1 0 1 (-1) 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 2 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 3 0 1 (-1) 0 0 1, by decide +kernel⟩,
    ⟨mat 2 (-2) 1 0 1 0 1 0 1, by decide +kernel⟩,
    ⟨mat 0 (-2) 1 0 1 0 (-1) 0 1, by decide +kernel⟩,
    ⟨mat 1 (-3) 1 0 1 0 0 (-1) 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 0 0 1 0 1 1 1, by decide +kernel⟩,
    ⟨mat 1 (-2) (-2) 0 1 1 0 1 2, by decide +kernel⟩,
    ⟨mat 1 (-2) 2 0 1 (-1) 0 1 0, by decide +kernel⟩,
    ⟨mat 1 (-2) 0 0 1 0 0 2 1, by decide +kernel⟩,
    ⟨mat 0 (-1) (-1) 1 1 (-1) 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-1) 2 (-1) 2 (-3) 0 0 1, by decide +kernel⟩,
    ⟨mat 2 (-1) 1 (-2) 2 (-1) 1 0 1, by decide +kernel⟩,
    ⟨mat 0 (-1) 1 0 2 (-1) (-1) 0 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 1 (-1) 3 (-1) 0 (-1) 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 1 1 (-1) 1 0 (-1) 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 2 0 1 (-2) 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 0 (-1) 1 (-1) 1 0 1, by decide +kernel⟩,
    ⟨mat 1 (-2) 0 1 1 (-1) (-1) 0 1, by decide +kernel⟩,
    ⟨mat 1 (-2) (-1) 0 0 (-1) 0 1 1, by decide +kernel⟩] : List (RawG)).getD i unity



def test (x y : RawG) (label : Nat) (w : Nat × Bool) : Bool :=
  let a := symmetry w.1
  let left := if w.2 then y else x
  let right := if w.2 then x else y
  same (times (transform a left.val) (rep label).val) (transform a right.val)

theorem rep_zero : same (rep 0).val unity.val = true := by decide +kernel

theorem inject_idx : ∀ i j : Fin 12, index i.val = index j.val → i = j := by decide +kernel


theorem idx_ne : ∀ i : Fin 12, (index i.val).1 ≠ (index i.val).2.1 := by decide +kernel

def auxElt (i : Nat) : RawG :=
  ([
    ⟨mat 1 1 0 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-1) 0 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 1 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 0 0 1 (-1) 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 0 0 1 0 0 1 1, by decide +kernel⟩,
    ⟨mat 1 0 0 0 1 0 0 (-1) 1, by decide +kernel⟩,
    ⟨mat 1 1 1 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 1 (-1) 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 1 1 0 1 1 0 0 1, by decide +kernel⟩,
    ⟨mat 1 1 (-1) 0 1 (-1) 0 0 1, by decide +kernel⟩,
    ⟨mat 1 1 0 0 1 0 1 0 1, by decide +kernel⟩,
    ⟨mat 1 1 0 0 1 0 (-1) 0 1, by decide +kernel⟩,
    ⟨mat 1 1 0 0 1 0 0 1 1, by decide +kernel⟩,
    ⟨mat 1 1 0 0 1 0 0 (-1) 1, by decide +kernel⟩,
    ⟨mat 1 (-1) (-1) 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-1) (-1) 0 1 1 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-1) 1 0 1 (-1) 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-1) 0 0 1 0 0 1 1, by decide +kernel⟩,
    ⟨mat 1 (-1) 0 0 1 0 0 (-1) 1, by decide +kernel⟩,
    ⟨mat 1 0 1 (-1) 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 1 0 1 1 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 1 0 1 (-1) 0 0 1, by decide +kernel⟩,
    ⟨mat 1 1 1 0 1 0 0 1 1, by decide +kernel⟩] : List (RawG)).getD i unity


def auxWitnesses (i : Nat) : List (Nat × Bool) :=
  ([
    [(0,false),(2,false),(2,false),(2,false),(3,false),(2,false),(4,false),(5,false),(12,false),(13,false),(16,false),(17,false),(20,false),(21,false),(1,false),(0,false),(1,false),(0,false),(1,false),(0,false),(1,true),(0,false),(5,true)],
    [(0,false),(0,false),(0,false),(1,false),(0,false),(1,false),(2,false),(3,false),(3,false),(2,false),(2,false),(3,false),(3,false),(2,false),(5,false),(12,false),(13,false),(20,false),(21,false),(2,false),(2,false),(3,true),(5,false)],
    [(1,false),(3,false),(0,false),(5,false),(7,false),(5,false),(0,false),(4,false),(2,true),(3,false),(4,false),(4,false),(6,true),(4,false),(6,false),(1,false),(0,true),(6,false),(4,true),(10,false),(12,false),(13,false),(20,false)],
    [(2,true),(1,true),(4,false),(0,false),(12,false),(12,false),(0,false),(0,true),(13,false),(1,false),(18,true),(19,true),(13,false),(13,false),(3,false),(14,false),(2,false),(14,false),(14,false),(10,true),(14,false),(4,false),(23,true)],
    [(1,false),(2,false),(7,true),(21,false),(0,false),(21,false),(6,true),(5,false),(15,true),(14,true),(16,true),(17,false),(0,false),(20,false),(5,true),(12,true),(13,true),(2,false),(23,false),(11,true),(20,false),(20,false),(0,false)],
    [(0,false),(3,false),(5,true),(20,false),(20,false),(0,false),(4,false),(7,true),(15,true),(14,true),(16,false),(17,true),(21,false),(0,false),(7,false),(12,true),(13,true),(22,false),(2,false),(11,true),(22,false),(22,false),(22,false)],
    [(5,false),(1,false),(2,false),(0,true),(6,false),(4,true),(0,false),(5,false),(7,false),(5,false),(5,false),(5,false),(7,false),(5,false),(1,false),(1,false),(1,false),(1,false),(5,true),(2,false),(3,false),(2,false),(3,false)],
    [(4,false),(0,false),(7,false),(0,false),(5,true),(7,false),(4,false),(0,false),(4,false),(6,false),(4,false),(4,false),(4,false),(6,false),(2,false),(0,false),(0,false),(4,true),(0,false),(7,false),(3,true),(7,false),(7,false)],
    [(13,false),(3,true),(2,false),(15,false),(15,false),(15,false),(6,false),(5,false),(0,false),(13,false),(14,false),(13,false),(13,false),(13,false),(2,true),(1,false),(0,false),(2,true),(3,true),(11,true),(2,false),(13,true),(12,false)],
    [(12,false),(2,true),(3,true),(2,false),(14,false),(14,false),(4,false),(7,false),(12,false),(0,false),(12,false),(15,false),(12,false),(12,false),(0,false),(1,false),(0,false),(2,true),(3,true),(3,true),(14,false),(7,false),(14,false)],
    [(17,false),(2,true),(4,true),(18,false),(16,false),(16,true),(17,false),(17,false),(14,true),(12,true),(0,false),(17,false),(19,false),(17,false),(2,true),(3,true),(2,true),(2,true),(1,false),(3,true),(2,true),(7,false),(16,false)],
    [(16,false),(3,true),(4,true),(19,false),(17,true),(17,false),(16,false),(16,false),(13,true),(15,true),(16,false),(0,false),(16,false),(18,false),(2,true),(3,true),(2,true),(0,false),(3,true),(7,false),(2,true),(7,false),(19,false)],
    [(21,false),(1,false),(6,false),(13,true),(2,false),(23,false),(7,true),(4,true),(21,false),(21,false),(18,false),(17,false),(0,false),(21,false),(2,true),(1,false),(1,false),(2,false),(1,false),(5,false),(23,false),(13,true),(4,false)],
    [(20,false),(0,false),(4,true),(13,true),(22,false),(2,false),(5,true),(6,true),(20,false),(20,false),(16,false),(19,false),(20,false),(0,false),(6,false),(0,false),(0,false),(0,false),(2,false),(3,true),(22,false),(5,false),(22,false)],
    [(2,false),(4,false),(5,false),(3,true),(5,false),(7,true),(2,false),(0,false),(2,false),(2,false),(2,false),(2,false),(2,false),(6,true),(0,false),(4,false),(6,false),(4,false),(6,false),(5,false),(5,false),(1,true),(5,false)],
    [(0,true),(13,false),(1,true),(12,false),(12,false),(12,false),(1,true),(2,false),(2,false),(3,false),(3,false),(3,false),(1,true),(0,true),(5,false),(0,false),(13,false),(13,false),(13,false),(3,false),(5,false),(12,false),(3,false)],
    [(1,true),(12,false),(0,false),(1,false),(13,false),(13,false),(3,false),(0,true),(2,false),(3,false),(2,false),(2,false),(1,true),(0,true),(7,false),(12,false),(0,false),(12,false),(12,false),(10,true),(15,true),(0,false),(23,true)],
    [(2,false),(21,false),(6,true),(14,true),(0,false),(20,false),(1,true),(4,false),(2,false),(2,false),(2,false),(3,false),(0,false),(2,false),(4,true),(21,false),(21,false),(0,false),(21,false),(1,true),(7,false),(20,false),(2,false)],
    [(3,false),(20,false),(4,false),(14,true),(21,false),(0,false),(5,false),(0,true),(3,false),(3,false),(2,false),(3,false),(3,false),(0,false),(6,true),(20,false),(20,false),(20,false),(0,false),(7,false),(15,true),(21,false),(23,true)],
    [(0,true),(2,true),(8,false),(10,false),(11,false),(11,false),(8,false),(7,true),(11,false),(3,false),(3,false),(3,false),(5,true),(3,false),(5,true),(3,true),(10,false),(1,false),(7,true),(0,false),(8,false),(9,false),(22,true)],
    [(1,false),(2,true),(13,false),(15,false),(20,true),(22,true),(3,true),(3,false),(0,false),(14,true),(2,false),(2,false),(15,false),(22,true),(5,true),(6,false),(15,false),(0,false),(15,false),(10,false),(0,false),(13,false),(13,false)],
    [(0,true),(3,false),(12,false),(5,false),(20,true),(22,true),(2,true),(7,true),(13,false),(4,false),(7,true),(7,true),(13,false),(2,false),(1,false),(12,true),(2,false),(20,true),(13,false),(11,false),(12,false),(0,false),(12,false)],
    [(5,false),(5,true),(21,false),(23,false),(3,false),(23,false),(1,false),(6,false),(20,false),(14,true),(16,true),(19,true),(5,false),(22,true),(5,true),(4,false),(23,false),(1,false),(23,false),(22,false),(21,false),(21,false),(0,false)]] : List (List (Nat × Bool))).getD i []


def auxInit (i : Nat) : Nat × Bool :=
  ([
    (0,false),
    (2,false),
    (4,false),
    (13,false),
    (20,false),
    (21,false),
    (0,false),
    (1,false),
    (0,false),
    (1,false),
    (19,true),
    (18,true),
    (0,false),
    (1,false),
    (3,false),
    (3,false),
    (2,false),
    (3,false),
    (2,false),
    (9,true),
    (4,false),
    (6,false),
    (4,false)] : List (Nat × Bool)).getD i (0,true)



theorem aux_test : allOf (fun i => allOf (fun j =>
    test (auxElt i) (auxElt j) (auxB i j) ((auxWitnesses i).getD j (0,true))) 23)
    23 = true := by decide +kernel

theorem aux_init : allOf (fun i => test unity (auxElt i) (auxLabels i) (auxInit i))
    23 = true := by decide +kernel

def refElt (i : Nat) : RawG :=
  ([
    ⟨mat 1 1 0 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 (-1) 0 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 1 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 (-1) 0 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 0 1 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 0 (-1) 1 0 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 0 0 1 1 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 0 0 1 (-1) 0 0 1, by decide +kernel⟩,
    ⟨mat 1 0 0 0 1 0 1 0 1, by decide +kernel⟩,
    ⟨mat 1 0 0 0 1 0 (-1) 0 1, by decide +kernel⟩,
    ⟨mat 1 0 0 0 1 0 0 1 1, by decide +kernel⟩,
    ⟨mat 1 0 0 0 1 0 0 (-1) 1, by decide +kernel⟩] : List (RawG)).getD i unity


def refWitnesses (i : Nat) : List (Nat × Bool) :=
  ([
    [(0,false),(2,false),(2,false),(3,false),(2,false),(2,false),(3,false),(2,false),(17,true),(16,true),(3,false),(2,false)],
    [(0,false),(0,false),(0,false),(1,false),(0,false),(0,false),(0,false),(1,false),(19,true),(18,true),(0,false),(1,false)],
    [(1,false),(3,false),(0,false),(5,false),(10,true),(8,true),(7,false),(5,false),(5,false),(5,false),(7,false),(5,false)],
    [(0,false),(2,false),(4,false),(0,false),(11,true),(9,true),(4,false),(6,false),(4,false),(4,false),(4,false),(6,false)],
    [(10,false),(10,false),(10,false),(11,false),(0,false),(10,false),(11,false),(10,false),(10,false),(11,false),(21,true),(20,true)],
    [(8,false),(8,false),(8,false),(9,false),(8,false),(0,false),(8,false),(9,false),(8,false),(9,false),(22,true),(23,true)],
    [(3,true),(0,true),(6,false),(5,false),(9,false),(10,false),(0,false),(13,false),(14,false),(13,false),(13,false),(13,false)],
    [(2,true),(1,true),(4,false),(7,false),(8,false),(11,false),(12,false),(0,false),(12,false),(15,false),(12,false),(12,false)],
    [(17,false),(19,false),(17,false),(17,false),(9,false),(11,false),(14,true),(12,true),(0,false),(17,false),(19,false),(17,false)],
    [(16,false),(18,false),(16,false),(16,false),(8,false),(10,false),(13,true),(15,true),(16,false),(0,false),(16,false),(18,false)],
    [(1,false),(2,false),(7,true),(4,true),(21,false),(22,false),(21,false),(21,false),(18,false),(17,false),(0,false),(21,false)],
    [(0,false),(3,false),(5,true),(6,true),(20,false),(23,false),(20,false),(20,false),(16,false),(19,false),(20,false),(0,false)]] : List (List (Nat × Bool))).getD i []


def refInit (i : Nat) : Nat × Bool :=
  ([
    (0,false),
    (2,false),
    (4,false),
    (5,false),
    (8,false),
    (10,false),
    (12,false),
    (13,false),
    (16,false),
    (17,false),
    (20,false),
    (21,false)] : List (Nat × Bool)).getD i (0,true)



theorem ref_test : allOf (fun i => allOf (fun j =>
    test (refElt i) (refElt j) (refB i j) ((refWitnesses i).getD j (0,true))) 12)
    12 = true := by decide +kernel

theorem ref_init : allOf (fun i => test unity (refElt i) (refLabels i) (refInit i))
    12 = true := by decide +kernel


theorem ref_idx : allOf (fun i => same (refElt i).val (basic (index i))) 12 = true :=
  by decide +kernel

theorem ref_labels : ∀ i : Fin 12, refLabels i.val = 1 := by decide +kernel
end LinearTest.Kazhdan
