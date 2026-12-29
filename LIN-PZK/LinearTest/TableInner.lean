import LinearTest.TableOffset
import LinearTest.NestedShapes
import LinearTest.TableCheck
import LinearTest.RunNested

/-!
# The nested register test from a single eight-coordinate table

Raw scalar bins and the three circular probes come from the shared
slots. The auxiliary base and correction charts may depend on both
outer coordinates. The incremented X slot is read by shifting the
first outer coordinate, independently of all inner shifts.
-/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Run
open InnerReadout (Port)
open scoped Classical BigOperators

/-- Four header gates, two nonproducts, and fifteen products with
two compiled gates each. -/
abbrev K : ℕ := 36

theorem branch_length {M : ℕ} (P R : Register M) (z : Run.Pair M) :
    (Run.branch P R z).length = K := rfl

inductive Item
  | d | V | x | y | s
  | localReg (i : Port)
  | corr (j : Fin K)
  deriving DecidableEq, Fintype

def baseKind : Item → Outer
  | .d | .V => .scalar
  | .x => .first .x
  | .y => .first .y
  | .s => .first .s
  | .localReg _ | .corr _ => .pair

abbrev InnerFile (M : ℕ) := ∀ j : Item, (Fin (depth (baseKind j)) → ZMod M) → Bundle M

variable {M : ℕ}

def nest (P R : Bundle M) (T : InnerFile M) : Run.Nested (reg P) (reg R) where
  d := (reg (T .d 0)).toRaw
  V := (reg (T .V 0)).toRaw
  X := ⟨fun n => (reg (T .x (unitArg n))).toRaw,
    fun n => (reg (T .y (unitArg n))).toRaw,
    fun n => (reg (T .s (unitArg n))).toRaw⟩
  table z i := reg (T (.localReg i) (pairArg z.1 z.2))
  Q z j := (reg (T (.corr (Fin.cast (branch_length _ _ _) j)) (pairArg z.1 z.2))).B

def rawSlot : Port → Item × Step
  | .scale => (.d,.zero)
  | .old .v => (.V,.zero)
  | .old .x => (.x,.zero)
  | .old .y => (.y,.zero)
  | .old .s => (.s,.zero)
  | .old .w => (.x,.outer)
  | i => (.localReg i,.zero)

def sharedKind : Kind → Bool
  | .scalar | .second _ => true
  | .first _ | .both _ _ => false

def sharedWindow (W : Item → Step → Window) (i : Port) : Window :=
  fun k => if sharedKind k then W (rawSlot i).1 (rawSlot i).2 k else W (.localReg i) .zero k

def activeCheck (C : List (Registers.Gate Port)) (h : C.length = K)
    (W : Item → Step → Window) : Bool :=
  testAt .unit C (sharedWindow W) (fun j => W (.corr (Fin.cast h j)) .zero)

def innerCheck (P R : Window) (W : Item → Step → Window) : Bool :=
  activeCheck (Run.branch (snapshot P) (snapshot R) (0,0))
    (branch_length (snapshot P) (snapshot R) (0,0)) W


def outerAt (x : Run.Pair M) : Step → Run.Pair M
  | .outer => (x.1+1,x.2)
  | .inner | .zero => x

def entry (T : InnerFile M) (x : Run.Pair M) (j : Item) (s : Step) : Bundle M :=
  T j (project (baseKind j) (outerAt x s))

def assembled (T : InnerFile M) (x : Run.Pair M) (i : Port) : Bundle M :=
  fun k => if sharedKind k then entry T x (rawSlot i).1 (rawSlot i).2 k
    else entry T x (.localReg i) .zero k

theorem assembled_observe (T : InnerFile M) (x : Run.Pair M) (z : Fin 8 → ZMod M) :
    sharedWindow (fun j s => observe (entry T x j s) z) =
      fun i => observe (assembled T x i) z := by
  funext i k s
  cases k <;> rfl

theorem assembled_reg (P R : Bundle M) (T : InnerFile M) (x : Run.Pair M) (i : Port) :
    reg (assembled T x i) = (nest P R T).reg x i := by
  cases i with
  | old j => cases j <;> rfl
  | _ => rfl

theorem sum_observe (P : Bundle M) (z : Fin 8 → ZMod M) :
    sumCarry (snapshot (observe P z)) (0,0) = sumCarry (reg P) (z 0,z 1) := by
  simp [sumCarry,snapshot,reg,observe,shift,first_eq,select,red,axis,Pi.single_apply]

theorem step_observe (P : Bundle M) (z : Fin 8 → ZMod M) :
    stepCarry (snapshot (observe P z)) 0 = stepCarry (reg P) (z 0) := by
  simp [stepCarry,snapshot,reg,observe,shift,scalar_eq,first_eq,select,red,axis,Pi.single_apply]

theorem branch_observe (P R : Bundle M) (z : Fin 8 → ZMod M) :
    Run.branch (snapshot (observe P z)) (snapshot (observe R z)) (0,0) =
      Run.branch (reg P) (reg R) (z 0,z 1) := by
  let f : (ℤ × ℤ) → (ℤ × ℤ) → List (Registers.Gate Port) := fun s t =>
    Registers.compile (NestedGate.circuit s t)
  exact congrArg₂ f
    (congrArg₂ Prod.mk (sum_observe P z) (sum_observe R z))
    (congrArg₂ Prod.mk (step_observe P z) (step_observe R z))

theorem active_congr {C D : List (Registers.Gate Port)} (h : C = D)
    (hc : C.length = K) (hd : D.length = K) (W : Item → Step → Window) :
    activeCheck C hc W = activeCheck D hd W := by
  subst D
  rfl

theorem active_eq (P R : Bundle M) (T : InnerFile M) (x : Run.Pair M) (z : Fin 8 → ZMod M) :
    activeCheck (Run.branch (reg P) (reg R) x) (branch_length _ _ _)
      (fun j s => observe (entry T x j s) z) =
      Run.nestedTest (nest P R T) x (root z) := by
  unfold activeCheck
  rw [assembled_observe]
  have h := check_observe (M:=M) (.unit : Port) (assembled T x)
    (Run.branch (reg P) (reg R) x)
    (fun j => entry T x (.corr (Fin.cast (branch_length _ _ _) j)) .zero) z
  simp only [assembled_reg P R] at h
  exact h

theorem outer_shift (z : Fin 8 → ZMod M) (s : Step) :
    ((z + red M (shift s)) 0,(z + red M (shift s)) 1) = outerAt (z 0,z 1) s := by
  cases s <;> simp [outerAt,shift,red,axis,Pi.single_apply]

theorem inner_eq (P R : Bundle M) (T : InnerFile M) (z : Fin 8 → ZMod M) :
    innerCheck (observe P z) (observe R z)
      (fun j s => observe (T j (project (baseKind j)
        ((z + red M (shift s)) 0,(z + red M (shift s)) 1))) (last z)) =
      Run.nestedTest (nest P R T) (z 0,z 1) (root (last z)) := by
  simp only [outer_shift]
  exact (active_congr (branch_observe P R z) _ _ _).trans
    (active_eq P R T (z 0,z 1) (last z))

/-- Encoding the full nested record is possible even for auxiliary
registers ignored by the shared-slot reads. -/
def innerEncode (P R : Bundle M) (D : Run.Nested (reg P) (reg R)) : InnerFile M
  | .d, _ => encodeReg { reg P with toRaw := D.d }
  | .V, _ => encodeReg { reg P with toRaw := D.V }
  | .x, z => encodeReg { reg P with toRaw := D.X.x (z (0 : Fin 1)) }
  | .y, z => encodeReg { reg P with toRaw := D.X.y (z (0 : Fin 1)) }
  | .s, z => encodeReg { reg P with toRaw := D.X.s (z (0 : Fin 1)) }
  | .localReg i, z => encodeReg (D.table (z (0 : Fin 2),z (1 : Fin 2)) i)
  | .corr j, z =>
    let x : Run.Pair M := (z (0 : Fin 2),z (1 : Fin 2))
    encodeReg { reg R with B := D.Q x (Fin.cast (branch_length (reg P) (reg R) x).symm j) }

theorem nest_encode (P R : Bundle M) (D : Run.Nested (reg P) (reg R)) :
    nest P R (innerEncode P R D) = D := by
  rfl

theorem nest_surjective (P R : Bundle M) : Function.Surjective (nest P R) :=
  fun D => ⟨innerEncode P R D,nest_encode P R D⟩

end LinearTest.Table8
