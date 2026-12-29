import TupleRun
import LinearTest.TableMove
import LinearTest.TableInner
import LinearTest.NestedJoin
import LinearTest.TableBinary

/-!
# Realizing tuple tests by finitely many binary chart queries

For each position, a fixed set of token types and translations suffices.
The alphabet is binary even on arbitrary table contents. The exposed first
scalar table has a distinguished chart, so its bit tables can be shared
between positions. These constructions adapt the reference eight-coordinate
chart observer and its register writer.
-/

noncomputable section
namespace PZK.Tuple.Template
open LinearTest LinearTest.Table8 LinearTest.ChartsRecovery LinearTest.Chart
open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

variable {n : ℕ} {R : (Fin n → ℕ) → Prop} (A : Template R)

local instance : Fintype A.W := A.finite
local instance : DecidableEq A.W := Classical.typeDecidableEq _

abbrev Core := A.Reg ⊕ Fin (Registers.compile A.gates).length
abbrev Token := (A.Core × Kind) ⊕ (A.W × Item × Kind)
def style : A.Token → Style
  | .inl (_,b) => .inl b
  | .inr (_,j,b) => .inr (baseKind j,b)

abbrev Book (M : ℕ) := ∀ j, (Fin (layout (A.style j)).width → ZMod M) → Bin
abbrev View := A.Token → Move → Bin

def finite_token : Fintype A.Token := inferInstance

variable {M : ℕ}

def register (g : A.Book M) (i : A.Reg) : Bundle M :=
  fun b => g (.inl (.inl i,b))

def correction (g : A.Book M) (i : Fin (Registers.compile A.gates).length) : Bundle M :=
  fun b => g (.inl (.inr i,b))

def innerFile (g : A.Book M) (i : A.W) : InnerFile M :=
  fun j => unpackSection (baseKind j) (fun b => g (.inr (i,j,b)))

def load [NeZero M] (g : A.Book M) : A.Candidate M where
  P i := reg (A.register g i)
  Q j := (reg (A.correction g j)).B
  inner i := nest (A.register g (.old i)) (A.register g .scale) (A.innerFile g i)

def visible (g : A.Book M) (z : Fin 8 → ZMod M) : A.View :=
  fun j t => g j (reduced M (layout (A.style j)).v (z + red M (move t)))

def front (W : A.View) (i : A.Core) : Window :=
  fun b t => W (.inl (i,b)) (t,.zero)

def back (W : A.View) (i : A.W) (j : Item) (s : Step) : Window :=
  fun b t => W (.inr (i,j,b)) (s,t)

def judge (W : A.View) : Bool :=
  testAt .unit (Registers.compile A.gates)
    (fun i => A.front W (.inl i)) (fun j => A.front W (.inr j)) &&
    decide (∀ i, innerCheck (A.front W (.inl (.old i))) (A.front W (.inl .scale))
      (A.back W i) = true)

variable (g : A.Book M) (z : Fin 8 → ZMod M)

theorem front_wire (i : A.Reg) :
    A.front (A.visible g z) (.inl i) = observe (A.register g i) z := by
  funext b t
  unfold front visible
  rw [move_zero]
  rfl

theorem front_cover (j : Fin (Registers.compile A.gates).length) :
    A.front (A.visible g z) (.inr j) = observe (A.correction g j) z := by
  funext b t
  unfold front visible
  rw [move_zero]
  rfl

theorem back_row (i : A.W) :
    A.back (A.visible g z) i = fun j s => observe (A.innerFile g i j
      (project (baseKind j) ((z + red M (shift s)) 0,(z + red M (shift s)) 1))) (last z) := by
  funext j s b t
  let y := z + red M (move (s,t))
  change g (.inr (i,j,b)) (reduced M (fullShape (baseKind j,b)).v y) = _
  have h := unpack_read (baseKind j) (fun b => g (.inr (i,j,b))) b y
  dsimp only [y] at h
  rw [move_first, move_last] at h
  exact h

variable [NeZero M]

theorem judge_eq :
    A.judge (A.visible g z) = (A.load g).accept (splitRoot M z) := by
  have hinner (i : A.W) : innerCheck (A.front (A.visible g z) (.inl (.old i)))
      (A.front (A.visible g z) (.inl .scale)) (A.back (A.visible g z) i) =
      Run.nestedTest ((A.load g).inner i) (z 0,z 1) (root (last z)) := by
    rw [front_wire,front_wire,back_row]
    exact inner_eq (A.register g (.old i)) (A.register g .scale) (A.innerFile g i) z
  unfold judge
  simp only [hinner]
  simp only [front_wire,front_cover,check_observe]
  rfl

theorem judge_rate : Run.rate (fun z => A.judge (A.visible g z)) = Run.rate (A.load g).accept := by
  simp_rw [judge_eq]
  exact Fintype.expect_equiv (splitRoot M) _ _ (fun _ => rfl)

variable (D : A.Candidate M)

private def ordinary : A.Core → Bundle M
  | .inl i => encodeReg (D.P i)
  | .inr j => encodeReg {D.P .unit with B := D.Q j}

private def insertRow (i : A.W) : InnerFile M :=
  innerEncode (encodeReg (D.P (.old i))) (encodeReg (D.P .scale)) (D.inner i)

def store : A.Book M
  | .inl (i,b) => A.ordinary D i b
  | .inr (i,j,b) => packSection (baseKind j) (A.insertRow D i j) b

private theorem inner_store (i : A.W) : A.innerFile (A.store D) i = A.insertRow D i := by
  funext j
  exact unpack_pack (baseKind j) (A.insertRow D i j)

theorem load_store : A.load (A.store D) = D := by
  have hh (i) : nest (A.register (A.store D) (.old i)) (A.register (A.store D) .scale)
      (A.innerFile (A.store D) i) = D.inner i := by
    rw [inner_store]
    rfl
  unfold load
  simp_rw [hh]
  rfl

/-- One distinguished name for the first scalar probe of each register. -/
def focus (i : A.Reg) : A.Token := .inl (.inl i, .second .x)

theorem focus_style (i : A.Reg) : A.style (A.focus i) = .inl (.second .x) := rfl

theorem focus_injective : Function.Injective A.focus := by
  intro i j h
  exact Sum.inl.inj (Prod.mk.inj (Sum.inl.inj h)).1

theorem load_focus (i : A.Reg) (t : ZMod M) :
    ((A.load g).P i).W.f t = (g (A.focus i) (unitArg t)).1 := rfl

theorem store_focus (i : A.Reg) (x : Fin 1 → ZMod M) :
    A.store D (A.focus i) x = ((D.P i).W.f (x 0),0) := rfl

end PZK.Tuple.Template
