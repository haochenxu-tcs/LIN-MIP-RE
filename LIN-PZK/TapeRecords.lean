import TapeRecordModels
import Advance.AliasDraw
import Advance.CanonBase
import Local

/-!
# Representative scans on a typed source

The only operations on a row or variable name are copying a name and
testing equality. A row is named by the last tape with its name. A variable
is named by the last tape-port pair carrying its name, including occurrences
in other rows. The coupling is a correctness proof and is never used by
the scan. The scan is independent of any ordering of the two alphabets.
-/

namespace PZK.TapeRecord
open LinearTest Game Parity Flat

section Search
variable {X : Type} [DecidableEq X] (f : ℕ → X)

/-- One query and one comparison per counter value. -/
def last (v : X) : ℕ → ℕ
  | 0 => 0
  | n+1 => if f n = v then n else last v n

theorem last_lt (v : X) {n : ℕ} (hn : 0 < n) : last f v n < n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [last]
    split
    · exact Nat.lt_succ_self _
    · cases n with
      | zero => exact Nat.zero_lt_one
      | succ n => exact Nat.lt_succ_of_lt (ih (Nat.succ_pos _))

theorem last_hit {v : X} {n j : ℕ} (hj : j < n) (he : f j = v) :
    f (last f v n) = v := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [last]
    split
    · assumption
    · rename_i h
      have hne : j ≠ n := by intro h'; subst j; contradiction
      exact ih (by omega)

end Search

def coins (t j : ℕ) : Bits t := fun i => bits j i.val

theorem coins_bits {t : ℕ} (x : Bits t) : coins t (bitsEquiv t x).val = x :=
  (bitsEquiv t).symm_apply_apply x

def col (i : ℕ) : Fin 4 := ⟨i%4,Nat.mod_lt _ (by decide)⟩

theorem col_val (i : Fin 4) : col i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem arity_le {R V : Type} (a : TapeRecord R V) : a.arity ≤ 4 := by
  unfold arity
  split <;> decide

variable {R V : Type} {t : ℕ} (s : Bits t → TapeRecord R V)

def rowAt (j : ℕ) := (s (coins t j)).name
def portAt (j : ℕ) := (s (coins t (j/4))).label (col j)

private theorem row_occurs (x : Bits t) : ∃ j < 2^t, rowAt s j = (s x).name :=
  ⟨_,(bitsEquiv t x).isLt,by rw [rowAt,coins_bits]⟩

private theorem port_occurs (x : Bits t) (i : Fin 4) :
    ∃ j < 4 * 2^t, portAt s j = (s x).label i := by
  let k := (bitsEquiv t x).val
  refine ⟨4*k+i.val,by have : k < 2^t := (bitsEquiv t x).isLt; omega,?_⟩
  rw [portAt,show (4*k+i.val)/4 = k by omega,show col (4*k+i.val) = i from
    Fin.ext (show (4*k+i.val)%4 = i.val by omega)]
  unfold k
  rw [coins_bits]

variable [DecidableEq R] [DecidableEq V]

def rowID (x : Bits t) : Fin (2^t) :=
  ⟨last (rowAt s) (s x).name (2^t),last_lt _ _ (by positivity)⟩

def portID (x : Bits t) (i : Fin 4) : Fin (4*2^t) :=
  ⟨last (portAt s) ((s x).label i) (4*2^t),last_lt _ _ (by positivity)⟩

omit [DecidableEq V] in
theorem row_hit (x : Bits t) : rowAt s (rowID s x).val = (s x).name := by
  obtain ⟨j,hj,he⟩ := row_occurs s x
  exact last_hit _ hj he

omit [DecidableEq R] in
theorem port_hit (x : Bits t) (i : Fin 4) :
    portAt s (portID s x i).val = (s x).label i := by
  obtain ⟨j,hj,he⟩ := port_occurs s x i
  exact last_hit _ hj he

omit [DecidableEq V] in
theorem row_eq (x y : Bits t) : rowID s x = rowID s y ↔ (s x).name = (s y).name := by
  constructor
  · intro h
    rw [← row_hit s x,← row_hit s y,h]
  · intro h
    unfold rowID
    simp only [h]

omit [DecidableEq R] in
theorem port_eq (x y : Bits t) (i j : Fin 4) :
    portID s x i = portID s y j ↔ (s x).label i = (s y).label j := by
  constructor
  · intro h
    rw [← port_hit s x i,← port_hit s y j,h]
  · intro h
    unfold portID
    simp only [h]

namespace Models
variable {s} {G : LCS} (m : Models s G)

omit [DecidableEq R] in
include m in
private theorem inj (x : Bits t) :
    Function.Injective (fun i : Fin (s x).arity => portID s x (col i.val)) := by
  intro i j h
  have he := (m.port x x (Fin.cast (m.arity x) i) (Fin.cast (m.arity x) j)).mp
    ((port_eq s x x _ _).mp h)
  exact Fin.cast_injective (m.arity x) (G.distinct _ he)

/-- The source LCS uses bounded tape representatives even if the original
typed alphabets contain unused elements or have no prescribed enumeration. -/
def game : LCS where
  tape := t
  rows := 2^t
  vars := 4*2^t
  draw := rowID s
  arity r := (s (coins t r.val)).arity
  positive _ := by unfold TapeRecord.arity; split <;> decide
  maxArity := 4
  width _ := arity_le _
  port r i := portID s (coins t r.val) (col i.val)
  distinct r := m.inj _
  rhs r := (s (coins t r.val)).rhs

theorem four : ArityFour m.game := fun _ => arity_le _

omit [DecidableEq V] in
private theorem drawn (x : Bits t) : G.draw (m.e (coins t (rowID s x).val)) = G.draw (m.e x) :=
  (m.row _ _).mp (row_hit s x)

theorem game_arity (x : Bits t) : m.game.arity (m.game.draw x) = G.arity (G.draw (m.e x)) :=
  (m.arity _).trans (congrArg G.arity (m.drawn x))

theorem game_rhs (x : Bits t) : m.game.rhs (m.game.draw x) = G.rhs (G.draw (m.e x)) :=
  (m.rhs _).trans (congrArg G.rhs (m.drawn x))

private theorem cast_port {r r' : Fin G.rows} (h : r = r') {i : Fin (G.arity r)}
    {i' : Fin (G.arity r')} (hi : i.val = i'.val) : G.port r i = G.port r' i' := by
  subst r'
  rw [Fin.ext hi]

def sameDraw : SameDraw m.game G PUnit PUnit where
  e := Equiv.prodCongr m.e (Equiv.refl PUnit)
  «alias» x y := (row_eq s x.1 y.1).trans (m.row x.1 y.1)
  arity x := m.game_arity x.1
  rhs x := m.game_rhs x.1
  port x y i j := by
    let a := coins t (rowID s x.1).val
    let b := coins t (rowID s y.1).val
    let p := Fin.cast (m.arity a) i
    let q := Fin.cast (m.arity b) j
    refine ((port_eq s a b (col i.val) (col j.val)).trans (m.port a b p q)).trans ?_
    exact iff_of_eq (congrArg₂ Eq
      (cast_port (m.drawn x.1) (i:=p) (i':=Fin.cast (m.game_arity x.1) i) rfl)
      (cast_port (m.drawn y.1) (i:=q) (i':=Fin.cast (m.game_arity y.1) j) rfl))

end Models
end PZK.TapeRecord
