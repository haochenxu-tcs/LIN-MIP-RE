import Recovery.MassWords
import Mathlib.Tactic.FinCases

/-!
# Six flags over three labelled copies

The label z names a corner in the first copy, with its other two
corners found by the two gluing bijections. There is no compatibility
assumption on the third gluing. Each panel generator may be taken from
either endpoint, transported to the original labels.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open scoped Classical

variable {F V E Z : Type} (G : Corners F V E)

structure Copies (Z : Type) where
  index : (Z × Fin 3 × Bool) ≃ F
  flip : ∀ z j, G.flip (index (z,j,true)) = index (z,j,false)
  label : Fin 3 → Equiv.Perm Z
  first : ∀ z, G.swap (index (label 0 z,0,true)) = index (label 1 z,1,true)
  second : ∀ z, G.swap (index (label 0 z,0,false)) = index (label 2 z,2,true)

namespace Copies
variable {G} (C : G.Copies Z)

def reorder : Equiv.Perm (Z × Fin 3 × Bool) where
  toFun x := (C.label x.2.1 x.1,x.2)
  invFun x := ((C.label x.2.1).symm x.1,x.2)
  left_inv := by rintro ⟨z,j,b⟩; simp
  right_inv := by rintro ⟨z,j,b⟩; simp

theorem base_eq (z : Z) (j : Fin 3) (b : Bool) :
    G.base (C.index (z,j,b)) = G.base (C.index (z,j,true)) := by
  cases b with
  | false => rw [← C.flip,G.base_flip]
  | true => rfl

def slots : G.ChamberSlots Z (Fin 3 × Bool) where
  flag := C.reorder.trans C.index
  root := (0,true)
  radial := by
    rintro z ⟨j,b⟩
    change G.base (C.index (C.label j z,j,b)) = G.base (C.index (C.label 0 z,0,true)) ∨ _
    fin_cases j
    · exact .inl (C.base_eq _ _ _)
    · right
      refine ⟨(0,true),rfl,?_⟩
      change G.base (G.swap (C.index (C.label 0 z,0,true))) =
        G.base (C.index (C.label 1 z,1,b))
      rw [C.first,C.base_eq _ _ b]
    · right
      refine ⟨(0,false),C.base_eq _ _ false,?_⟩
      change G.base (G.swap (C.index (C.label 0 z,0,false))) =
        G.base (C.index (C.label 2 z,2,b))
      rw [C.second,C.base_eq _ _ b]

def move (j : Fin 3) (U : Equiv.Perm Z) : Equiv.Perm Z :=
  (C.label j).trans (U.trans (C.label j).symm)

def PanelMove (T : Equiv.Perm Z) : Prop :=
  ∃ (j : Fin 3) (b : Bool) (U : Equiv.Perm Z), C.move j U = T ∧
    ∀ z, G.edge (C.index (U z,j,b)) = G.edge (C.index (z,j,b))

theorem shared {T : Equiv.Perm Z} (h : C.PanelMove T) : C.slots.Shared T := by
  obtain ⟨j,b,U,rfl,he⟩ := h
  intro z
  refine ⟨(j,b),(j,b),G.edge_base ?_⟩
  change G.edge (C.index (C.label j (C.move j U z),j,b)) = G.edge (C.index (C.label j z,j,b))
  simp only [move,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact he _

def PanelWord (D : ℕ) (T : Equiv.Perm Z) : Prop :=
  ∃ w : List (Equiv.Perm Z), (∀ U ∈ w, C.PanelMove U) ∧ w.prod = T ∧ w.length ≤ D

theorem word {D : ℕ} {T : Equiv.Perm Z} (h : C.PanelWord D T) : C.slots.Word D T := by
  obtain ⟨w,hw,rfl,hD⟩ := h
  exact ⟨w,fun U hU => C.shared (hw U hU),rfl,hD⟩

end Copies
end LinearTest.Pruning.Corners
