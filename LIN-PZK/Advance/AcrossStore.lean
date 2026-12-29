import Advance.AcrossFamily
import Advance.AcrossTile

/-! # One finite extension for the free actions of an entire stage -/
noncomputable section
namespace LinearTest.Path.Store
open Equiv Filter ExpanderMass PanelRepair Expand
open scoped Classical Topology
set_option maxHeartbeats 180000

variable {Γ I J X : Type} [Fintype I] [Fintype X] {a : I → Γ} {h δ ε : ℝ}
    (S : Stage a h X)
    {M : ∀ A, Marks J I (S.Space A) (S.action A ∘ a) δ}
    (R : ∀ A, Tile (M A) h ε)

abbrev Space := Halo.Total X (fun A => (R A).e)
abbrev old : X ↪ Space S R := Halo.base X _
abbrev move (p : Perm X) : Perm (Space S R) := Halo.move _ p
abbrev raw (A : S.Cell) : S.Space A ↪ X := Function.Embedding.subtype _
abbrev rest (A : S.Cell) : ↥(R A).Y ↪ (R A).Z := Function.Embedding.subtype _
abbrev put (A : S.Cell) : (R A).Z ↪ Space S R :=
  Halo.component (raw S) (fun A => (R A).e) A
abbrev incl (A : S.Cell) : ↥(R A).Y ↪ Space S R :=
  Halo.core (raw S) (fun A => (R A).e) (rest S R) A

theorem old_eq (A : S.Cell) (x : S.Space A) :
    old S R x.val = put S R A ((R A).e x) :=
  (Halo.component_old (raw S) (fun A => (R A).e) A x).symm

theorem move_old (p : Perm X) (x : X) :
    move S R p (old S R x) = old S R (p x) := rfl

theorem raw_separate : Halo.Separate (raw S) := by
  intro A B h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  apply h
  apply Subtype.ext
  exact (S.component A x).symm.trans ((congrArg (Decomp.tag S.K) he.symm).trans (S.component B y))

theorem separate : Halo.Separate (incl S R) :=
  Halo.cores_separate (raw S) (fun A => (R A).e) (rest S R) (raw_separate S)

theorem missing_raw : Halo.missing (raw S) = Decomp.missing S.K := by
  ext x
  constructor
  · exact fun hx A hA h => hx ⟨A,hA⟩ ⟨⟨x,h⟩,rfl⟩
  · rintro hx A ⟨y,rfl⟩
    exact hx A.val A.property y.property

end LinearTest.Path.Store
