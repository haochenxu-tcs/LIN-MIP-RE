import Advance.Packet
import Advance.TransRegroup
/-! Group components by the isomorphism class of their finite elementary
abelian group, and choose a single model for every class. No classification
theorem or choice of a preferred order on bases is needed. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span
namespace Packet
open Expand.Regroup
variable {I J Ω : Type} {p : ℕ} [Fact p.Prime] (K : I → Packet J Ω p)

def rank (i : I) : Set I := {l | Nonempty ((K i).A ≃* (K l).A)}

abbrev Sorts := Ranks (rank K)
def rep (j : Sorts K) : I := j.property.choose
abbrev Model (j : Sorts K) := (K (rep K j)).A

theorem iso (j : Sorts K) (i : Fiber (rank K) j) :
    Nonempty ((K i.val).A ≃* Model K j) := by
  have he : rank K i.val = rank K (rep K j) :=
    i.property.trans j.property.choose_spec.symm
  change rep K j ∈ rank K i.val
  rw [he]
  exact ⟨MulEquiv.refl _⟩

def frame (j : Sorts K) (i : Fiber (rank K) j) : (K i.val).A ≃* Model K j :=
  (iso K j i).some

variable (m : I → ℕ) (j : Sorts K)
abbrev Copies := X (rank K) m j

def inFrame (x : Copies K m j) : Patch Ω (Model K j) p :=
  let P := (K x.1.val).patch
  ⟨P.size,P.link,P.τ.comp (frame K j x.1).symm.toMonoidHom,P.g,P.code,P.d⟩

def names (x : Copies K m j) (a : J) : Model K j :=
  frame K j x.1 ((K x.1.val).label a)

theorem invariant (x : Copies K m j)
    (hi : Character.Invariant (Character.pull _ (K x.1.val).patch.τ) (K x.1.val).patch.code) :
    Character.Invariant (Character.pull _ (inFrame K m j x).τ) (inFrame K m j x).code := by
  intro a y hy
  have he : Character.pull (ZMod p) (inFrame K m j x).τ a y =
      Character.pull (ZMod p) (K x.1.val).patch.τ ((frame K j x.1).symm a) y := by
    funext z
    change y ((K x.1.val).patch.τ ((frame K j x.1).symm (a⁻¹)) z) = _
    rw [map_inv]
    rfl
  rw [he]
  exact hi _ y hy

theorem shift_eq (x : Copies K m j) (a : J) :
    (inFrame K m j x).τ (names K m j x a) =
      (K x.1.val).patch.τ ((K x.1.val).label a) := by
  simp [inFrame,names]

theorem native_eq (x : Copies K m j) (a : J) (V : J → Perm Ω)
    (hs : ∀ b : Model K j, b*b = 1) :
    (Framing.native (inFrame K m j x) (V a) (names K m j x a) : ℝ) /
      (inFrame K m j x).size = (K x.1.val).shift V a := by
  unfold Framing.native
  rw [inv_eq_of_mul_eq_one_right (hs _),shift_eq]
  rfl

end Packet
end LinearTest.Hon.FiniteImage
