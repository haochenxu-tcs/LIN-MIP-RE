import LinearTest.SmoothGenerators
import LinearTest.RankSequence

/-! # Concrete ground words for the integral chart and split stabilizers
The read of a stabilizer word is its inverse. Translation words have the
positive sign before applying the right-action read convention. -/
noncomputable section
namespace LinearTest.Draw
open Parity Words Test Atom Finset Chart ChartsRecovery
open scoped BigOperators Classical Matrix

abbrev Ground (r : ℕ) := Levi.Index (Bits 4) 3 r
abbrev ground (r : ℕ) : Ground r → Block 3 r := Levi.chartGen choose r

variable {r : ℕ}

def colAt (i : Fin 3) (z : Fin r → ℤ) := Levi.col (Levi.slot i z)

theorem colAt_zero (i : Fin 3) : colAt i (0 : Fin r → ℤ) = 1 := by
  have he : Levi.slot i (0 : Fin r → ℤ) = 0 := by ext; simp [Levi.slot]
  rw [colAt,he]
  rfl

theorem colAt_add (i : Fin 3) (x y : Fin r → ℤ) :
    colAt i (x+y) = colAt i x * colAt i y := by
  unfold colAt
  rw [Levi.slot_add,Levi.col_add]

theorem colAt_inv (i : Fin 3) (x : Fin r → ℤ) :
    colAt i (-x) = (colAt i x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← colAt_add,add_neg_cancel,colAt_zero])).symm

def positive (i : Fin 3) (j : Fin r) (n : ℕ) : W (Ground r) :=
  List.replicate n (.inr (.inr (i,j)),true)

theorem eval_positive (i : Fin 3) (j : Fin r) (n : ℕ) :
    word (orient (ground r)) (positive i j n) = colAt i ((n:ℤ) • axis j) := by
  induction n with
  | zero => simp [positive,word,colAt_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_comm (n:ℤ),add_smul,one_smul,colAt_add,← ih]
    unfold positive
    rw [List.replicate_succ,word]
    rfl

def signed (i : Fin 3) (j : Fin r) : ℤ → W (Ground r)
  | .ofNat n => positive i j n
  | .negSucc n => Test.inv (positive i j (n+1))

theorem eval_signed (i : Fin 3) (j : Fin r) (n : ℤ) :
    word (orient (ground r)) (signed i j n) = colAt i (n • axis j) := by
  cases n with
  | ofNat n => exact eval_positive i j n
  | negSucc n =>
    rw [signed,inv_eval,eval_positive,Int.negSucc_eq,neg_smul,colAt_inv,Nat.cast_succ]

def column (i : Fin 3) (z : Fin r → ℤ) : W (Ground r) :=
  (List.finRange r).flatMap (fun j => signed i j (z j))

theorem eval_column (i : Fin 3) (z : Fin r → ℤ) :
    word (orient (ground r)) (column i z) = colAt i z := by
  have h (l : List (Fin r)) :
      word (orient (ground r)) (l.flatMap (fun j => signed i j (z j))) =
        colAt i ((l.map fun j => z j • axis j).sum) := by
    induction l with
    | nil => simp [word,colAt_zero]
    | cons j l ih =>
      rw [List.flatMap_cons,MarkerWord.append,eval_signed,ih,List.map_cons,List.sum_cons,colAt_add]
  rw [column,h]
  have he : ((List.finRange r).map fun j => z j • axis j).sum = z := by
    rw [← Fin.sum_univ_def]
    exact axis_expand z
  rw [he]

def rowFirst (r : ℕ) : W (Ground r) := [(.inr (.inl 0),true)]

theorem eval_rowFirst (r : ℕ) :
    word (orient (ground r)) (rowFirst r) = Levi.row r (axis (0 : Fin 3)) := by
  rw [rowFirst,word,word,mul_one]
  rfl

def translate (z : Fin r → ℤ) : W (Ground r) :=
  Test.inv (column 0 z ++ rowFirst r) ++ (rowFirst r ++ column 0 z)

theorem eval_translate (z : Fin r → ℤ) :
    word (orient (ground r)) (translate z) = translation 3 z := by
  rw [translate,MarkerWord.append,inv_eval,MarkerWord.append,MarkerWord.append,
    eval_column,eval_rowFirst,colAt,Levi.make_center,inv_mul_cancel_left]

def fixedGenerators (v : Shape r) : Ground r → stabilizer 3 v.v :=
  Levi.stabilizerGen choose v.v v.w v.split

def guardWord (v : Shape r) : Ground r → W (Ground r)
  | .inl b => [(.inl b,false)]
  | .inr (.inl i) => [(.inr (.inl i),false)]
  | .inr (.inr (i,j)) => Test.inv (column i (kernelProj v.v v.w (axis j)))

theorem eval_guard (v : Shape r) (s : Ground r) :
    (word (orient (ground r)) (guardWord v s))⁻¹ = (fixedGenerators v s).val := by
  rcases s with b|i|⟨i,j⟩
  · simp [guardWord,word,orient,fixedGenerators,ground,Levi.chartGen,Levi.stabilizerGen]
  · simp [guardWord,word,orient,fixedGenerators,ground,Levi.chartGen,Levi.stabilizerGen]
  · rw [guardWord,inv_eval,eval_column,inv_inv]
    rfl

def width (F : Finset (Fin r → ℤ)) : ℕ := F.sup (fun z => (translate z).length)

theorem width_le (F : Finset (Fin r → ℤ)) (z : Fin r → ℤ) (hz : z ∈ F) :
    (translate z).length ≤ width F := le_sup (f := fun z => (translate z).length) hz

end LinearTest.Draw
