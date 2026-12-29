import LinearTest.TableMove
import LinearTest.TableInner
import LinearTest.TableOffset
import LinearTest.NestedJoin

/-! # The fixed register names, local tests and reconstructed arithmetic tables -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset
open scoped Classical BigOperators
open Arithmetic

variable {k M L : ℕ} (H : PolyGate.Poly k)

abbrev Main := Reg H ⊕ Fin (Circuit H).length
abbrev Plain := Main H ⊕ Bool
abbrev Token := (Plain H × Kind) ⊕ (PolyGate.Wire H × Item × Kind)
abbrev Site := Option (Fin 5)
def view : Token H → Style
  | .inl (_,b) => .inl b
  | .inr (_,j,b) => .inr (baseKind j,b)

abbrev Book (L M : ℕ) :=
  ∀ j, ZMod L → (Fin (layout (view H j)).width → ZMod M) → Bin
abbrev Samples := Token H → Site → Move → Bin

def main (g : Book H L M) (i : Plain H) (x : ZMod L) : Bundle M :=
  fun b => g (.inl (i,b)) x

def register (g : Book H L M) (i : Reg H) : Bundle M := main H g (.inl (.inl i)) 0
def correction (g : Book H L M) (j : Fin (Circuit H).length) : Bundle M :=
  main H g (.inl (.inr j)) 0
def row (g : Book H L M) (i : PolyGate.Wire H) : InnerFile M :=
  fun j => unpackSection (baseKind j) (fun b => g (.inr (i,j,b)) 0)

def tables [NeZero M] (g : Book H L M) : Run.Tables H L M where
  P i := reg (register H g i)
  Q j := (reg (correction H g j)).B
  inner i := nest (register H g (.old i)) (register H g .scale) (row H g i)
  ext := extTable (main H g (.inr false)) (main H g (.inr true) 0)

def visible [NeZero L] (g : Book H L M) (E : ZMod L) (p : Run.Pair L)
    (z : Fin 8 → ZMod M) : Samples H :=
  fun j s t => g j (sites E p s) (reduced M (layout (view H j)).v (z + red M (move t)))

def front (W : Samples H) (i : Plain H) (s : Site) : Window :=
  fun b t => W (.inl (i,b)) s (t,.zero)
def wire (W : Samples H) (i : Reg H) := front H W (.inl (.inl i)) none
def cover (W : Samples H) (j : Fin (Circuit H).length) := front H W (.inl (.inr j)) none
def back (W : Samples H) (i : PolyGate.Wire H) (j : Item) (s : Step) : Window :=
  fun b t => W (.inr (i,j,b)) none (s,t)

def decideAt [NeZero L] (E : ZMod L) (p : Run.Pair L) (W : Samples H) : Bool :=
  Run.allB [testAt .unit (Circuit H) (wire H W) (cover H W),
    decide (∀ i, innerCheck (wire H W (.old i)) (wire H W .scale) (back H W i) = true),
    extCheck (front H W (.inr false)) (front H W (.inr true) none)
      (wire H W .scale) (wire H W (.old (PolyGate.code H))) E p]

variable [NeZero L] (g : Book H L M) (E : ZMod L) (p : Run.Pair L) (z : Fin 8 → ZMod M)

theorem front_eq (i : Plain H) (s : Site) :
    front H (visible H g E p z) i s = observe (main H g i (sites E p s)) z := by
  funext b t
  unfold front visible
  rw [move_zero]
  rfl

theorem wire_eq (i : Reg H) :
    wire H (visible H g E p z) i = observe (register H g i) z :=
  front_eq H g E p z _ none

theorem cover_eq (j : Fin (Circuit H).length) :
    cover H (visible H g E p z) j = observe (correction H g j) z :=
  front_eq H g E p z _ none

theorem back_eq (i : PolyGate.Wire H) :
    back H (visible H g E p z) i = fun j s => observe (row H g i j
      (project (baseKind j) ((z + red M (shift s)) 0,(z + red M (shift s)) 1))) (last z) := by
  funext j s b t
  let y := z + red M (move (s,t))
  change g (.inr (i,j,b)) 0 (reduced M (fullShape (baseKind j,b)).v y) = _
  have h := unpack_read (baseKind j) (fun b => g (.inr (i,j,b)) 0) b y
  dsimp only [y] at h
  rw [move_first, move_last] at h
  exact h

end LinearTest.Table8
