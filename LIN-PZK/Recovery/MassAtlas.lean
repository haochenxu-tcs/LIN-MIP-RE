import LinearTest.StarCore
import LinearTest.StarPrune
import Mathlib.Data.Fintype.Sigma

/-! # Three labelled pair spaces before gluing -/
noncomputable section
namespace LinearTest.PanelRepair
open Star Pruning
open scoped Classical

abbrev Tag := Fin 3 × Bool

structure Pair (p : ℕ) (L X : Type) [Group L] [MulAction L X] where
  U : Type
  [add : AddCommGroup U]
  [modu : Module (ZMod p) U]
  [fin : Fintype U]
  V : Type
  [finV : Fintype V]
  [action : MulAction L V]
  free : ∀ v : V, Function.Injective (fun a : L => a • v)
  chart : (V × W U p) ≃ X
  equivariant : ∀ (a : L) v w, chart (a • v,w) = a • chart (v,w)

attribute [instance] Pair.add Pair.modu Pair.fin Pair.finV Pair.action

structure Atlas (p : ℕ) [Fact p.Prime] (L X : Type) [Group L] [MulAction L X] where
  j : Fin 3 → Pair p L X
  kind : Tag → Fin 3
  D : Fin 3 → Type
  [add : ∀ k, AddCommGroup (D k)]
  [modu : ∀ k, Module (ZMod p) (D k)]
  move : ∀ t : Tag, D (kind t) → X → X
  rowMap : ∀ i, D (kind (i,true)) ≃ₗ[ZMod p] (j i).U
  lineMap : ∀ i, D (kind (i,false)) ≃ₗ[ZMod p] ZMod p
  rows : ∀ i d v w, move (i,true) d ((j i).chart (v,w)) =
    (j i).chart (v,row (rowMap i d) w)
  lines : ∀ i d v w, move (i,false) d ((j i).chart (v,w)) =
    (j i).chart (v,line (lineMap i d) w)
  rev : Tag → Tag
  rev_sq : Function.Involutive rev
  distinct : ∀ t, (rev t).1 ≠ t.1
  same : ∀ t, kind t = kind (rev t)
  glue : Tag → Equiv.Perm X
  back : ∀ t x, glue (rev t) (glue t x) = x
  commute : ∀ (a : L) t x, glue t (a • x) = a • glue t x
  match_move : ∀ t d x, glue t (move t d x) =
    move (rev t) (cast (congrArg D (same t)) d) (glue t x)

attribute [instance] Atlas.add Atlas.modu

namespace Atlas
variable {p : ℕ} [Fact p.Prime] {L X : Type} [Group L] [MulAction L X] (P : Atlas p L X)

abbrev V := Σ i, (P.j i).V
abbrev F (X : Type) := X × Tag
abbrev E (X : Type) := Tag × Set X

def base (f : F X) : P.V := ⟨f.2.1,((P.j f.2.1).chart.symm f.1).1⟩
def edge (f : F X) : E X := (f.2,Set.range fun d => P.move f.2 d f.1)
def swapFn (f : F X) : F X := (P.glue f.2 f.1,P.rev f.2)
def flipFn (f : F X) : F X := (f.1,f.2.1,!f.2.2)

theorem swap_inv : Function.Involutive P.swapFn := by
  rintro ⟨x,t⟩
  simp only [swapFn,P.back,P.rev_sq t]

theorem flip_inv : Function.Involutive (flipFn (X:=X)) := by
  rintro ⟨x,i,b⟩
  simp [flipFn]

def swap : Equiv.Perm (F X) := P.swap_inv.toPerm _
def flip (X : Type) : Equiv.Perm (F X) := (flip_inv (X:=X)).toPerm _

def erased (f : F X) : Prop :=
  flip X (P.swap (flip X f)) ≠ P.swap (flip X (P.swap f))

end Atlas
end LinearTest.PanelRepair
