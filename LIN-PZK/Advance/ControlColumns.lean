import Advance.ControlTranslate
import Advance.ControlKaz

/-! Column words in arbitrary groups, before imposing the chart
relations. The argument keeps the order of the actual spelling. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom
open scoped Classical Matrix

variable {r : ℕ} {G : Type} [Group G]

def columnName (j : Fin r) : Controls r := .inl (.inr (.inr (0,j)))
def columnGen (u : Controls r → G) (j : Fin r) := u (columnName j)
def rowElem (u : Controls r → G) := word (orient (nativeMark u)) (rowFirst r)

theorem positive_eval (u : Controls r → G) (j : Fin r) (n : ℕ) :
    word (orient (nativeMark u)) (Draw.positive 0 j n) = columnGen u j ^ n := by
  induction n with
  | zero => simp [Draw.positive,word]
  | succ n ih =>
    unfold Draw.positive at *
    rw [List.replicate_succ,word,ih,pow_succ']
    rfl

theorem signed_eval (u : Controls r → G) (j : Fin r) (n : ℤ) :
    word (orient (nativeMark u)) (Draw.signed 0 j n) = columnGen u j ^ n := by
  cases n with
  | ofNat n => rw [Draw.signed,positive_eval,Int.ofNat_eq_natCast,zpow_natCast]
  | negSucc n =>
    rw [Draw.signed,inv_eval,positive_eval,Int.negSucc_eq,zpow_neg,← Nat.cast_succ,zpow_natCast]

theorem column_eval (u : Controls r → G) (z : Lattice r) :
    word (orient (nativeMark u)) (Draw.column 0 z) = shifts (columnGen u) z := by
  unfold Draw.column shifts
  induction List.finRange r with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons,MarkerWord.append,signed_eval,ih,List.map_cons,List.prod_cons]

theorem move_eq (u : Controls r → G) (z : Lattice r) :
    word (orient u) (move z) =
      (shifts (columnGen u) z * rowElem u)⁻¹ * (rowElem u * shifts (columnGen u) z) := by
  rw [move,rename_eval]
  change word (orient (nativeMark u)) (Draw.translate z) = _
  rw [Draw.translate,MarkerWord.append,inv_eval,MarkerWord.append,MarkerWord.append,
    column_eval]
  rfl

theorem column_true (i j : Fin r) :
    Commute (motion (columnName i)) (motion (columnName j)) := by
  have h (k : Fin r) : motion (columnName k) = groundIncl r (colAt 0 (axis k)) := rfl
  rw [h,h]
  apply Commute.map
  change colAt 0 (axis i) * colAt 0 (axis j) = _
  rw [← colAt_add,← colAt_add,add_comm]

theorem extend_relation (a b : Fin r → G) (R : G)
    (ha : ∀ i j, Commute (a i) (a j))
    (hb : ∀ i j, Commute (b i) (b j))
    (hc : ∀ x y, Commute (shifts b x) (shifts a y))
    (he : ∀ i, (a i * R)⁻¹ * (R * a i) = b i)
    (z : Lattice r) :
    (shifts a z * R)⁻¹ * (R * shifts a z) = shifts b z := by
  let p := fun x => R * shifts a x = shifts a x * R * shifts b x
  have step (x y) (hx : p x) : p (x+y) ↔ p y := by
    unfold p at *
    have hba : Commute (shifts b x) (shifts b y) := by
      apply shifts_comm
      intro j
      exact (shifts_comm _ _ _ (fun i => hb i j)).symm
    rw [shifts_add _ ha,shifts_add _ hb,← mul_assoc R,hx, mul_assoc _ (shifts b x),
      (hc x y).eq,hba.eq]
    simp only [← mul_assoc,mul_right_cancel_iff]
    simp only [mul_assoc,mul_left_cancel_iff]
  have h0 : p 0 := by simp [p,shifts_zero]
  let K : AddSubgroup (Lattice r) := {
    carrier := {x | p x}
    zero_mem' := h0
    add_mem' := fun {x y} hx hy => (step x y hx).mpr hy
    neg_mem' := fun {x} hx => (step x (-x) hx).mp (by rw [add_neg_cancel]; exact h0) }
  have hK (i : Fin r) : axis i ∈ K := by
    change p _
    unfold p
    rw [shifts_axis,shifts_axis]
    exact (inv_mul_eq_iff_eq_mul.mp (he i))
  have hz : z ∈ K := by
    rw [← axis_expand z]
    exact K.sum_mem fun i _ => K.zsmul_mem (hK i) _
  exact inv_mul_eq_iff_eq_mul.mpr hz

end LinearTest.Hon.Generate.Center
