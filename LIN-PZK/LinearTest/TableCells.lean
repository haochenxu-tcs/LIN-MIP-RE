import LinearTest.TableShapes

/-! # From eight-dimensional chart tables to scalar and two-variable registers -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset Run
open scoped Classical BigOperators

abbrev Bin := CircleBin × LiftBin
abbrev Cell (M : ℕ) (k : Kind) := (Fin (shape k).width → ZMod M) → Bin
abbrev Bundle (M : ℕ) := ∀ k, Cell M k

variable {M : ℕ}
def reg (f : Bundle M) : Register M :=
  let p (a : Axis) : ZMod M → Probe3 M := fun x =>
    ⟨fun t => (f (.both a .x) (pairArg x t)).1,
     fun t => (f (.both a .y) (pairArg x t)).1,
     fun t => (f (.both a .s) (pairArg x t)).1⟩
  { W := ⟨fun t => (f (.second .x) (unitArg t)).1,
          fun t => (f (.second .y) (unitArg t)).1,
          fun t => (f (.second .s) (unitArg t)).1⟩
    a := (f .scalar 0).2
    B := ⟨p .x,p .y,p .s⟩
    b := ⟨fun x => (f (.first .x) (unitArg x)).2,
          fun x => (f (.first .y) (unitArg x)).2,
          fun x => (f (.first .s) (unitArg x)).2⟩ }

inductive Step | zero | outer | inner deriving Fintype, DecidableEq
def shift : Step → Fin 8 → ℤ
  | .zero => 0
  | .outer => axis 0
  | .inner => axis 2

abbrev Window := Kind → Step → Bin

/-- A finite lookup table used only at input 0. Index 1 is the incremented
entry. The gate predicate never consults any other entry. -/
def snapshot (g : Window) : Register 2 :=
  let p (a : Axis) (x : ZMod 2) : Probe3 2 :=
    ⟨fun t => (g (.both a .x) (if t = 1 then .inner else if x = 1 then .outer else .zero)).1,
     fun _ => (g (.both a .y) .zero).1,
     fun _ => (g (.both a .s) .zero).1⟩
  { W := ⟨fun t => (g (.second .x) (if t = 1 then .inner else .zero)).1,
          fun _ => (g (.second .y) .zero).1,
          fun _ => (g (.second .s) .zero).1⟩
    a := (g .scalar .zero).2
    B := ⟨p .x,p .y,p .s⟩
    b := ⟨fun x => (g (.first .x) (if x = 1 then .outer else .zero)).2,
          fun _ => (g (.first .y) .zero).2,
          fun _ => (g (.first .s) .zero).2⟩ }

def root (z : Fin 8 → ZMod M) : Root M M := ((z 0,z 1),(z 2,z 3))
def observe (f : Bundle M) (z : Fin 8 → ZMod M) : Window :=
  fun k s => f k (reduced M (shape k).v (z + red M (shift s)))

theorem scalar_eq (z : Fin 8 → ZMod M) :
    reduced M (shape .scalar).v z = 0 := by
  funext i
  exact Fin.elim0 i

set_option maxHeartbeats 800000 in
theorem reg_observe (f : Bundle M) (z : Fin 8 → ZMod M) :
    regTest (snapshot (observe f z)) ((0,0),(0,0)) = regTest (reg f) (root z) := by
  simp [regTest,Run.slice,probe3,diff,snapshot,reg,observe,root,shift,first_eq,second_eq,both_eq,
    scalar_eq,select,red,axis,Pi.single_apply]

theorem unit_observe (f : Bundle M) (z : Fin 8 → ZMod M) :
    unitTest (snapshot (observe f z)) ((0,0),(0,0)) = unitTest (reg f) (root z) := by
  simp [unitTest,snapshot,reg,observe,root,shift,second_eq,scalar_eq,select]

set_option maxHeartbeats 800000 in
theorem mult_observe (u i j h q : Bundle M) (z : Fin 8 → ZMod M) :
    multTest (snapshot (observe u z)) (snapshot (observe i z)) (snapshot (observe j z))
      (snapshot (observe h z)) (snapshot (observe q z)).B ((0,0),(0,0)) =
    multTest (reg u) (reg i) (reg j) (reg h) (reg q).B (root z) := by
  simp [multTest,probe3,sumCarry,stepCarry,snapshot,reg,observe,root,shift,
    scalar_eq,first_eq,second_eq,both_eq,select,red,axis,Pi.single_apply]

end LinearTest.Table8
