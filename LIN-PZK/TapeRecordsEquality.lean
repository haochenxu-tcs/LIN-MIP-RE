import TapeRecordsRun
import Convert

/-!
# Comparing typed questions in the parity converter

A fixed finite symbol comparison is used at each column. Each column
is charged for a forward and a return step. Row names have a tag followed
by two bit strings or a single bit. There is one comparison on the full
variable identifier or the row identifier at each representative step.
-/
namespace PZK.TapeRecord.Equality
open LinearTest Time Time.Encode Parity

section Names
variable {A : Type} [DecidableEq A]

def bus : {m : ℕ} → Bus A m → Bus A m → Bool × ℕ
  | 0,_,_ => (true,1)
  | _+1,x,y =>
    let z := bus (x ∘ Fin.succ) (y ∘ Fin.succ)
    (decide (x 0 = y 0) && z.1,z.2+2)

theorem bus_spec {m : ℕ} (x y : Bus A m) :
    ((bus x y).1 = true ↔ x = y) ∧ (bus x y).2 = 2*m+1 := by
  induction m with
  | zero =>
    rw [bus]
    exact ⟨iff_of_true rfl (Subsingleton.elim _ _),rfl⟩
  | succ n ih =>
    obtain ⟨he,ht⟩ := ih (x ∘ Fin.succ) (y ∘ Fin.succ)
    simp only [bus,Bool.and_eq_true,decide_eq_true_eq,he,ht]
    constructor
    · constructor
      · rintro ⟨h0,h⟩
        funext i
        exact Fin.cases h0 (fun j => congrFun h j) i
      · intro h
        subst y
        exact ⟨rfl,rfl⟩
    · omega

def row {m b : ℕ} : RowKey m b → RowKey m b → Bool × ℕ
  | .inl x,.inl y =>
    let r := bus x.1 y.1
    let u := bus x.2 y.2
    (r.1 && u.1,r.2+u.2+2)
  | .inr x,.inr y => (x == y,3)
  | _,_ => (false,1)

theorem row_spec {m b : ℕ} (x y : RowKey m b) :
    ((row x y).1 = true ↔ x = y) ∧ (row x y).2 ≤ 2*(m+b+2) := by
  rcases x with x|x <;> rcases y with y|y
  · simp only [row,Bool.and_eq_true,(bus_spec _ _).1,(bus_spec _ _).2,Sum.inl.injEq,
      Prod.ext_iff]
    exact ⟨trivial,by omega⟩
  all_goals
    simp [row]
    omega

end Names

section Scan
variable {X : Type}

def byTest (f : ℕ → X) (eqv : X → X → Bool × ℕ) (v : X) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | n+1 =>
    let h := eqv (f n) v
    if h.1 then (n,1,h.2) else
      let q := byTest f eqv v n
      (q.1,q.2.1+1,q.2.2+h.2)

theorem byTest_spec [DecidableEq X] (f : ℕ → X) (eqv : X → X → Bool × ℕ) (v : X) (n C : ℕ)
    (h : ∀ a b, ((eqv a b).1 = true ↔ a = b) ∧ (eqv a b).2 ≤ C) :
    (byTest f eqv v n).1 = (measured f v n).1 ∧
    (byTest f eqv v n).2.1 = (measured f v n).2 ∧
    (byTest f eqv v n).2.2 ≤ (measured f v n).2*C := by
  induction n with
  | zero => simp [byTest,measured]
  | succ n ih =>
    rw [byTest,measured]
    simp only [(h (f n) v).1]
    split
    · simpa only [true_and,one_mul] using And.intro (rfl : n = n)
        (And.intro (rfl : (1:ℕ) = 1) (h (f n) v).2)
    · exact ⟨ih.1,congrArg Nat.succ ih.2.1,
        by dsimp only; rw [Nat.succ_mul]; exact Nat.add_le_add ih.2.2 (h (f n) v).2⟩

end Scan

section Converter
variable {A : Type} {p t n L : ℕ} [Fact p.Prime]

theorem span_length (p t n L : ℕ) [Fact p.Prime] :
    t + TestCost.extra p n L = span p t + WordGame.bits (cap p n L) + 2 := by
  simp only [TestCost.extra,span,slots,cap,Nat.mul_one,Nat.add_assoc]

def price (b : ℕ) := 2 * (b+2)

theorem row_bound (x y : Convert.rowType p t n L) :
    ((row x y).1 = true ↔ x = y) ∧ (row x y).2 ≤ price (t + TestCost.extra p n L) := by
  obtain ⟨h₁,h₂⟩ := row_spec x y
  refine ⟨h₁,h₂.trans ?_⟩
  unfold price
  rw [span_length]
  omega

theorem column_bound [DecidableEq (Convert.cellType A p n L)]
    (x y : Convert.columnType A p t n L) :
    ((bus x y).1 = true ↔ x = y) ∧ (bus x y).2 ≤ price (t + TestCost.extra p n L) := by
  obtain ⟨h₁,h₂⟩ := bus_spec x y
  refine ⟨h₁,h₂.trans_le ?_⟩
  unfold price
  rw [span_length]
  omega

variable [DecidableEq (Convert.cellType A p n L)]
    (s : Bits (t + TestCost.extra p n L) →
      TapeRecord (Convert.rowType p t n L) (Convert.columnType A p t n L))

omit [DecidableEq (Convert.cellType A p n L)] in
theorem rowScan_spec (j : ℕ) :
    let u := byTest (rowAt s) row (s (coins _ (j/256))).name (2^(t+TestCost.extra p n L))
    u.1 = (rowScan s j).1 ∧ u.2.1 = (rowScan s j).2 ∧
      u.2.2 ≤ (rowScan s j).2 * price (t+TestCost.extra p n L) :=
  byTest_spec _ _ _ _ _ (row_bound (p:=p) (t:=t) (n:=n) (L:=L))

theorem portScan_spec (j : ℕ) (i : Fin 4) :
    let u := byTest (portAt s) bus ((s (selected s j)).label i) (4*2^(t+TestCost.extra p n L))
    u.1 = (portScan s j i).1 ∧ u.2.1 = (portScan s j i).2 ∧
      u.2.2 ≤ (portScan s j i).2 * price (t+TestCost.extra p n L) :=
  byTest_spec _ _ _ _ _ (column_bound (A:=A) (p:=p) (t:=t) (n:=n) (L:=L))

/-- All equality costs in one execution. Unused ports are charged too. -/
def comparisons (j : ℕ) : ℕ :=
  (byTest (rowAt s) row (s (coins _ (j/256))).name (2^(t+TestCost.extra p n L))).2.2 +
    ∑ i, (byTest (portAt s) bus ((s (selected s j)).label i)
      (4*2^(t+TestCost.extra p n L))).2.2

theorem comparisons_le (j : ℕ) : comparisons s j ≤
    accesses s j * price (t+TestCost.extra p n L) := by
  unfold comparisons accesses
  rw [Nat.add_mul,Nat.add_mul,Finset.sum_mul]
  exact Nat.add_le_add ((rowScan_spec s j).2.2.trans (Nat.le_add_left _ _))
    (Finset.sum_le_sum fun i _ => (portScan_spec s j i).2.2)

/-- Runtime allowing an arbitrary price for an invocation of the source.
The extra charge for the typed names covers all comparisons, including rewinding. -/
theorem runtime_le (c j : ℕ) :
    runtime s c j + comparisons s j ≤
      runtime s (c + price (t+TestCost.extra p n L)) j := by
  unfold runtime readCost
  refine (Nat.add_le_add_left (comparisons_le s j) _).trans_eq ?_
  ring

end Converter
end PZK.TapeRecord.Equality
