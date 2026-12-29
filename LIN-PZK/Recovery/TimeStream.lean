import LinearTest.BinaryHardwire

/-! # Single-pass binary computation for P §6

A configuration consists of a finite control, the remaining read-only input
and two append-only binary output tapes. Each transition consults only the
next input symbol and the control. It reads one symbol or writes at most one
bit on each output tape. No arithmetic on the represented integers and no
operations on unbounded strings are primitive instructions.
-/

namespace LinearTest.Time
open Reduction

abbrev Word := List Bool

/-- Reading end-of-input leaves the exhausted input tape in place.
An emission appends the specified bit to tape one and a zero to tape two.
The stop instruction appends a final one to tape two. -/
inductive Op (Q : Type) where
  | read : Q → Op Q
  | emit : Bool → Q → Op Q
  | stop : Op Q

structure Stream where
  Q : Type
  finite : Finite Q
  init : Q
  step : Q → Option Bool → Op Q

/-- Outputs are recorded in chronological order. The zero-fuel branch
requires the caller to pay even for the last transition. -/
def Stream.run (T : Stream) : ℕ → T.Q → Word → Option (Word × Word)
  | 0, _, _ => none
  | n+1, q, x =>
    match T.step q x.head? with
    | .read q' => T.run n q' x.tail
    | .emit b q' => (T.run n q' x).map fun y => (b :: y.1, false :: y.2)
    | .stop => some ([], [true])

def Stream.eval (T : Stream) (fuel : ℕ) (x : Word) := T.run fuel T.init x

/-- Bounded word buffers are representable by finitely many control states. -/
abbrev Buffer (n : ℕ) := {w : Word // w.length ≤ n}

theorem buffer_finite (n : ℕ) : Finite (Buffer n) := by
  let e : Buffer n → Fin (2^(n+1)) := fun w => ⟨payload w.val,
    (payload_bounds w.val).2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ w.property))⟩
  apply Finite.of_injective e
  intro u v h
  exact Subtype.ext (payload_injective (congrArg Fin.val h))

structure Template where
  header : Word
  letter : Bool → Word
  trailer : Word

namespace Template
variable (F : Template)

/-- The prefix, the two possible substitutions and the suffix are all fixed
when the machine is built, before the input is known. -/
def bound := F.header.length + (F.letter false).length +
  (F.letter true).length + F.trailer.length

abbrev State := Buffer F.bound × Bool

def beginHeader : F.State := (⟨F.header, by unfold bound; omega⟩, false)
def beginLetter (b : Bool) : F.State :=
  (⟨F.letter b, by cases b <;> unfold bound <;> omega⟩, false)
def beginTrailer : F.State := (⟨F.trailer, by unfold bound; omega⟩, true)

/-- The Boolean records whether the trailer is being emitted. -/
def step : F.State → Option Bool → Op F.State
  | (⟨b :: w, hw⟩, t), _ =>
      .emit b (⟨w, by simp only [List.length_cons] at hw; omega⟩, t)
  | (⟨[], _⟩, true), _ => .stop
  | (⟨[], _⟩, false), some b => .read (F.beginLetter b)
  | (⟨[], _⟩, false), none => .read F.beginTrailer

def machine : Stream where
  Q := F.State
  finite := by
    letI : Finite (Buffer F.bound) := buffer_finite _
    exact inferInstanceAs (Finite (Buffer F.bound × Bool))
  init := F.beginHeader
  step := F.step

def mark (s : Word) : Word × Word :=
  (s,List.replicate s.length false ++ [true])

theorem emit (w : Word) (hw : w.length ≤ F.bound) (t : Bool) (n : ℕ) (x y : Word)
    (hr : F.machine.run n (⟨[],Nat.zero_le _⟩,t) x = some (mark y)) :
    F.machine.run (w.length+n) (⟨w,hw⟩,t) x = some (mark (w ++ y)) := by
  induction w with
  | nil => simpa using hr
  | cons b w ih =>
    have h : w.length ≤ F.bound := Nat.le_trans (Nat.le_succ w.length) hw
    rw [List.length_cons, Nat.succ_add, Stream.run]
    change (F.machine.run (w.length+n) (⟨w,h⟩,t) x).map
      (fun z => (b :: z.1,false :: z.2)) = _
    rw [ih h]
    simp [mark, List.replicate_succ]

def body (x : Word) := x.flatMap F.letter ++ F.trailer
def output (x : Word) := F.header ++ F.body x

theorem run_body (x : Word) (n : ℕ) (h : (F.body x).length + x.length + 2 ≤ n) :
    F.machine.run n (⟨[],Nat.zero_le _⟩,false) x = some (mark (F.body x)) := by
  induction x generalizing n with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      have hs : (F.body []).length = F.trailer.length := by simp [body]
      rw [Stream.run]
      change F.machine.run n F.beginTrailer [] = _
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show F.trailer.length + 1 ≤ n by omega)
      rw [hj, Nat.add_assoc, Nat.add_comm 1 j]
      have hz : F.machine.run (j+1) (⟨[],Nat.zero_le _⟩,true) [] = some (mark []) := by
        rw [Stream.run]
        rfl
      simpa only [body, List.flatMap_nil, List.nil_append, List.append_nil, beginTrailer]
        using F.emit F.trailer F.beginTrailer.1.property true (j+1) [] [] hz
  | cons b x ih =>
    have hb : F.body (b :: x) = F.letter b ++ F.body x := by
      simp [body, List.flatMap_cons]
    rw [hb, List.length_append, List.length_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show (F.letter b).length ≤ n by omega)
      rw [hb, Stream.run]
      change F.machine.run n (F.beginLetter b) x = _
      rw [hj]
      exact F.emit _ (F.beginLetter b).1.property false j x _ (ih j (by omega))

theorem correct (x : Word) (fuel : ℕ)
    (h : (F.output x).length + x.length + 2 ≤ fuel) :
    F.machine.eval fuel x = some (mark (F.output x)) := by
  rw [output, List.length_append] at h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show F.header.length ≤ fuel by omega)
  rw [hj]
  exact F.emit _ F.beginHeader.1.property false j x _ (F.run_body x j (by omega))

end Template
end LinearTest.Time
