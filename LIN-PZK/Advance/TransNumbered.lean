import Advance.TransCutRank
import Advance.ControlMass
/-! # Completion on numbered copies at each fixed rank
The permutation is prescribed exactly where the partial cell matching
both survives the signal cut and has an available equal number. -/
noncomputable section
namespace LinearTest.Expand.Stage.Cut
open Equiv ExpanderMass Regroup
open scoped Classical BigOperators
variable {G I Ω R : Type} [Fintype I] [Fintype Ω] {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p) (α : ℝ)
    (r : Cut.Signal s f α → R) (U : Perm Ω) (δ : ℝ) (j : Ranks r)

abbrev Copies := Regroup.X r (Cut.signalSize s f α) j

def numbered (x y : Copies s f α r j) : Prop :=
  s.Pair U δ x.1.val.val y.1.val.val ∧ x.2.val = y.2.val

theorem copies_eq {x y : Copies s f α r j}
    (he : x.1.val.val = y.1.val.val) (hn : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨k,y⟩
  obtain rfl : i = k := Subtype.ext (Subtype.ext he)
  exact congrArg (Sigma.mk i) (Fin.ext hn)

theorem numbered_right (hd : δ ≤ 1/2) {x y z : Copies s f α r j}
    (hy : numbered s f α r U δ j x y) (hz : numbered s f α r U δ j x z) : y = z :=
  copies_eq s f α r j (hy.1.right hz.1 hd) (hy.2.symm.trans hz.2)

theorem numbered_left (hd : δ ≤ 1/2) {x y z : Copies s f α r j}
    (hy : numbered s f α r U δ j y x) (hz : numbered s f α r U δ j z x) : y = z :=
  copies_eq s f α r j (hy.1.left hz.1 hd) (hy.2.trans hz.2.symm)

variable [DecidableEq R]

theorem complete (hd : δ ≤ 1/2) :
    ∃ π : Perm (Copies s f α r j), ∀ x y, numbered s f α r U δ j x y → π x = y := by
  let N := numbered s f α r U δ j
  let L := {x // ∃ y, N x y}
  let g (x : L) := x.property.choose
  have hg (x : L) : N x.val (g x) := x.property.choose_spec
  have hi : Function.Injective g := by
    intro x y he
    have hx := hg x
    rw [he] at hx
    exact Subtype.ext (numbered_left s f α r U δ j hd hx (hg y))
  let e := Equiv.ofInjective g hi
  refine ⟨e.extendSubtype, ?_⟩
  intro x y hxy
  have hx : ∃ z, N x z := ⟨y,hxy⟩
  rw [Equiv.extendSubtype_apply_of_mem e x hx]
  exact numbered_right s f α r U δ j hd (hg ⟨x,hx⟩) hxy

def moves : Perm (Copies s f α r j) :=
  if hd : δ ≤ 1/2 then (complete s f α r U δ j hd).choose else 1

theorem moves_apply (hd : δ ≤ 1/2) {x y : Copies s f α r j}
    (hxy : numbered s f α r U δ j x y) : moves s f α r U δ j x = y := by
  rw [moves,dif_pos hd]
  exact (complete s f α r U δ j hd).choose_spec x y hxy

theorem moves_inv (hd : δ ≤ 1/2) {x y : Copies s f α r j}
    (hxy : numbered s f α r U⁻¹ δ j x y) : (moves s f α r U δ j)⁻¹ x = y := by
  have he : moves s f α r U δ j y = x :=
    moves_apply s f α r U δ j hd ⟨by simpa only [inv_inv] using hxy.1.symm,hxy.2.symm⟩
  rw [← he,Perm.inv_apply_self]

end LinearTest.Expand.Stage.Cut
