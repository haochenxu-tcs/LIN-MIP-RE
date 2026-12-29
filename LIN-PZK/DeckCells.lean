import DeckWork

/-!
# Residue formulas for the group operations in the sparse deck

One filtered scan over all nine-entry words implements the enumeration.
The inverse of a group element uses minors only. No search for a lift,
a determinant inverse, or a solution of a group equation is required.
-/

noncomputable section
namespace PZK.Input.Index.Budget.DeckWork
open LinearTest LinearTest.Draw Matrix
open scoped Classical Matrix

variable (w : Instance)

abbrev RingAt := Residue (Address.level w.m + 1)
abbrev MatrixAt := Mat (RingAt w)

def determinant (A : MatrixAt w) :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 -
  A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
  A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

theorem determinant_eq (A : MatrixAt w) : determinant w A = A.det := (det_fin_three A).symm

abbrev Words9 := AddressGroup.Candidate (Address.level w.m + 1)

def retain (z : Words9 w) : Option (Group w) :=
  let A := AddressGroup.matrix (Address.level w.m+1) z
  if h : determinant w A = 1 then some ⟨A,(determinant_eq w A).symm.trans h⟩ else none

theorem retain_eq (z : Words9 w) :
    retain w z = AddressGroup.collect (Address.level w.m+1) z := by
  unfold retain AddressGroup.collect
  dsimp only
  split <;> rename_i h
  · rw [dif_pos ((determinant_eq w _).symm.trans h)]
  · rw [dif_neg (mt ((determinant_eq w _).trans ·) h)]

/-- The first field is the list in candidate order. The second field
counts all visits, including visits to rejected matrices. -/
def scan : List (Words9 w) → List (Group w) × ℕ
  | [] => ([],0)
  | z :: l =>
    let p := scan l
    ((retain w z).elim p.1 (fun g => g :: p.1),p.2+1)

theorem scan_eq (l : List (Words9 w)) :
    scan w l = (l.filterMap (AddressGroup.collect (Address.level w.m+1)),l.length) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [scan,ih,retain_eq,List.filterMap_cons]
    cases AddressGroup.collect (Address.level w.m+1) z <;> rfl

theorem scan_all :
    scan w (List.ofFn id) = (Multiply.enum w,Fintype.card (Words9 w)) := by
  rw [scan_eq,List.length_ofFn,Fintype.card_fin]
  rfl

theorem mul_entry (A B : Group w) (i j : Fin 3) :
    (A*B).val i j =
      A.val i 0 * B.val 0 j + A.val i 1 * B.val 1 j + A.val i 2 * B.val 2 j := by
  change (A.val * B.val) i j = _
  rw [Matrix.mul_apply,Fin.sum_univ_three]

def minors (A : MatrixAt w) : MatrixAt w :=
  !![A 1 1 * A 2 2 - A 1 2 * A 2 1,
    -(A 0 1 * A 2 2) + A 0 2 * A 2 1,
    A 0 1 * A 1 2 - A 0 2 * A 1 1;
    -(A 1 0 * A 2 2) + A 1 2 * A 2 0,
    A 0 0 * A 2 2 - A 0 2 * A 2 0,
    -(A 0 0 * A 1 2) + A 0 2 * A 1 0;
    A 1 0 * A 2 1 - A 1 1 * A 2 0,
    -(A 0 0 * A 2 1) + A 0 1 * A 2 0,
    A 0 0 * A 1 1 - A 0 1 * A 1 0]

theorem inverse_eq (A : Group w) : (A⁻¹).val = minors w A.val :=
  adjugate_fin_three _

theorem anchor_entry (g : Multiply.Generator) (i j : Fin 3) :
    (Multiply.gen w g).val i j = ((g.val.val i j : ℤ) : RingAt w) := rfl

end PZK.Input.Index.Budget.DeckWork
