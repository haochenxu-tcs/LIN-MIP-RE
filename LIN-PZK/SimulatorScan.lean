import Padding

/-!
## A fixed finite-state simulator on a public row record

Each column gives a bit of the queried variable name together with the
corresponding bits of the zero pin and four port names. Missing ports are
filled with the zero pin. The width, right-hand side and three independent
coins are finite parameters of the output table. The running time below
measures the scan after the requested row record has been supplied.
-/
namespace PZK.SimulatorScan
open LinearTest.Game Simulation

abbrev Track := Option (Fin 4)
abbrev Column := Bool × (Track → Bool)
abbrev Flags := Track → Bool

def initial : Flags := fun _ => true

/-- A separate equality flag compares Bob's name with each of the five tracks. -/
def step (s : Flags) (x : Column) : Flags := fun j => s j && (x.1 == x.2 j)

/-- The counter records the number of transitions, and the finite control does
not read it. -/
def scan : List Column → Flags → Flags × ℕ
  | [], s => (s,0)
  | x :: xs, s =>
    let out := scan xs (step s x)
    (out.1,out.2+1)

theorem scan_length (xs : List Column) (s : Flags) : (scan xs s).2 = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih (step s x))

theorem scan_flag (j : Track) (xs : List Column) (s : Flags) :
    (scan xs s).1 j = true ↔ s j = true ∧ ∀ x ∈ xs, x.1 = x.2 j := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons x xs ih => simp [scan, ih, step, and_assoc]

variable {m n : ℕ}

def code (u : Fin m) : BitVec (Nat.clog 2 m) := BitVec.ofFin (Padding.index u)

def track (p : Fin n → Fin m) (z : Fin m) : Track → Fin m
  | none => z
  | some i => if h : i.val < n then p ⟨i.val,h⟩ else z

def columns (p : Fin n → Fin m) (z u : Fin m) : List Column :=
  List.ofFn (fun j : Fin (Nat.clog 2 m) =>
    ((code u).getLsbD j.val, fun i => (code (track p z i)).getLsbD j.val))

theorem flags_correct (p : Fin n → Fin m) (z u : Fin m) (j : Track) :
    (scan (columns p z u) initial).1 j = true ↔ track p z j = u := by
  rw [scan_flag]
  constructor
  · rintro ⟨_,h⟩
    have he : code u = code (track p z j) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      exact h _ (List.mem_ofFn.mpr ⟨⟨i,hi⟩, rfl⟩)
    exact Fin.ext (congrArg (fun x => x.toFin.val) he.symm)
  · intro h
    refine ⟨rfl,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    simp [h]

theorem flags_card : Fintype.card Flags = 32 := by
  simp [Flags,Track,Fintype.card_fun]

/-- This output table has finite domain independent of the game or input. -/
def finish (w : Fin 5) (t : Bool) (c : Coins) (s : Flags) :
    (Fin w.val → Bool) × Bool :=
  let hit (i : Fin w.val) := s (some (Fin.castLE (by omega : w.val ≤ 4) i))
  (alice t c,
   if s none then false
   else if ∃ i, hit i = true then decide (∃ i, hit i = true ∧ alice t c i = true)
   else c.2.2)

/-- Equality of actual outputs for each fixed three-bit tape, with no averaging. -/
theorem correct (hn : n ≤ 4) (p : Fin n → Fin m) (z u : Fin m) (t : Bool) (c : Coins) :
    let out := scan (columns p z u) initial
    out.2 = Nat.clog 2 m ∧
      finish ⟨n,by omega⟩ t c out.1 = Simulation.simulate z u p t c := by
  dsimp only
  refine ⟨by rw [scan_length, columns, List.length_ofFn], ?_⟩
  have h (i : Fin n) :
      (scan (columns p z u) initial).1 (some (Fin.castLE hn i)) = true ↔ p i = u := by
    rw [flags_correct]
    simp [track,i.isLt]
  have h0 : (scan (columns p z u) initial).1 none = true ↔ u = z :=
    (flags_correct p z u none).trans eq_comm
  simp [finish,h,h0,Simulation.simulate]

end PZK.SimulatorScan
