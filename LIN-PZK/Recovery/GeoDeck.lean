import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic

/-! # Components of a partly erased incidence system
The partition is defined by all real functions constant along surviving
crossings. This gives precisely the connectedness property needed by
the local spectral argument, with no chosen representatives. -/
noncomputable section
namespace LinearTest.Repair
open Finset
open scoped Classical

structure Deck (F V : Type) where
  atV : F → V
  rev : Equiv.Perm F
  tip : Equiv.Perm F
  live : F → Prop
  rev_sq : Function.Involutive rev
  tip_sq : Function.Involutive tip
  vert_tip : ∀ x, atV (tip x) = atV x
  tip_ne : ∀ x, tip x ≠ x
  distinct : ∀ x, atV x ≠ atV (rev x)
  braid : ∀ x, live x → tip (rev (tip x)) = rev (tip (rev x))
  tip_live : ∀ x, live x → live (tip x)
  rev_live : ∀ x, live x → live (rev x)

namespace Deck
variable {F V : Type} (D : Deck F V)

def Flat (f : V → ℝ) := ∀ x, D.live x → f (D.atV x) = f (D.atV (D.rev x))
def label (v : V) : Set V := {w | ∀ f, D.Flat f → f v = f w}

theorem label_iff {v w : V} : D.label v = D.label w ↔
    ∀ f, D.Flat f → f v = f w := by
  constructor
  · intro h
    change w ∈ D.label v
    rw [h]
    exact fun _ _ => rfl
  · intro h
    ext z
    exact ⟨fun k f hf => (h f hf).symm.trans (k f hf),
      fun k f hf => (h f hf).trans (k f hf)⟩

theorem crossing (x : F) (hx : D.live x) :
    D.label (D.atV x) = D.label (D.atV (D.rev x)) :=
  D.label_iff.mpr (fun _ hf => hf x hx)

abbrev Part := {s : Set V // ∃ x, D.live x ∧ D.label (D.atV x) = s}
abbrev Positions (u : D.Part) := {x // D.live x ∧ D.label (D.atV x) = u.val}
def partOf (x : F) (hx : D.live x) : D.Part := ⟨D.label (D.atV x),x,hx,rfl⟩

variable {D} (u : D.Part)
theorem inhabited : Nonempty (D.Positions u) := by
  obtain ⟨j,hj,h⟩ := u.property
  exact ⟨j,hj,h⟩

def r : Equiv.Perm (D.Positions u) where
  toFun j := ⟨D.rev j, D.rev_live _ j.property.1,
    (D.crossing _ j.property.1).symm.trans j.property.2⟩
  invFun j := ⟨D.rev j, D.rev_live _ j.property.1,
    (D.crossing _ j.property.1).symm.trans j.property.2⟩
  left_inv _ := Subtype.ext (D.rev_sq _)
  right_inv _ := Subtype.ext (D.rev_sq _)

def t : Equiv.Perm (D.Positions u) where
  toFun j := ⟨D.tip j, D.tip_live _ j.property.1,
    (congrArg D.label (D.vert_tip _)).trans j.property.2⟩
  invFun j := ⟨D.tip j, D.tip_live _ j.property.1,
    (congrArg D.label (D.vert_tip _)).trans j.property.2⟩
  left_inv _ := Subtype.ext (D.tip_sq _)
  right_inv _ := Subtype.ext (D.tip_sq _)

abbrev Vertex := {v : V // D.label v = u.val ∧ ∃ x, D.live x ∧ D.atV x = v}

def vertex (j : D.Positions u) : Vertex u :=
  ⟨D.atV j, j.property.2, j, j.property.1, rfl⟩

theorem covered : Function.Surjective (vertex u) := by
  rintro ⟨v,h,⟨x,hx,rfl⟩⟩
  exact ⟨⟨x,hx,h⟩,rfl⟩

theorem connected (f : Vertex u → ℝ) (h : ∀ j, f (vertex u j) = f (vertex u (r u j)))
    (v w : Vertex u) : f v = f w := by
  let g : V → ℝ := fun z => if hz : D.label z = u.val ∧ ∃ x, D.live x ∧ D.atV x = z then
    f ⟨z,hz⟩ else 0
  have he (y : Vertex u) : g y.val = f y := dif_pos y.property
  have hg : D.Flat g := by
    intro x hx
    by_cases hu : D.label (D.atV x) = u.val
    · let j : D.Positions u := ⟨x,hx,hu⟩
      exact (he (vertex u j)).trans ((h j).trans (he (vertex u (r u j))).symm)
    · have hu' : D.label (D.atV (D.rev x)) ≠ u.val :=
        fun h' => hu ((D.crossing x hx).trans h')
      simp [g,hu,hu']
  exact (he v).symm.trans ((D.label_iff.mp (v.property.1.trans w.property.1.symm) g hg).trans (he w))

end Deck
end LinearTest.Repair
