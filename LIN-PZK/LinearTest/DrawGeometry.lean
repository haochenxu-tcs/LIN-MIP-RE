import LinearTest.DrawPlan

/-! # The simultaneous rank family of a concrete plan
Ranks and links are geometric input data. The tests, access words, table
names, predicates and offsets are fixed by the plan, with exactly the
same point assignment as for the actual sampled tests. -/
noncomputable section
namespace LinearTest.Draw.Plan
open Finset Parity Test BitGame ExternalPorts ChartsRecovery Atom Equiv Character
open scoped BigOperators Classical

variable {r k p : ℕ} {O : Type} (P : Plan r k O)

structure Points (p : ℕ) where
  A : Type
  [finite : Fintype A]
  [dec : DecidableEq A]
  dim : A → ℕ
  f : A → ZMod p
  native : P.Native → Perm (Pt dim)
  external : GroupAt P.m → Perm (Pt dim)

attribute [instance] Points.finite Points.dec

variable {P} [Fact p.Prime] (S : P.Points p)

def Points.read : P.Alphabet → Perm (Pt S.dim) := Sum.elim S.native S.external

def Points.error (v : P.Base) (u : W P.Alphabet → Bool) :=
  𝔼 z, pointLoss u S.read S.f (P.remaining v z)

structure Geometry where
  I : Type
  X : I → Type
  B : I → Type
  [fi : Fintype I]
  [fx : ∀ j, Fintype (X j)]
  [nx : ∀ j, Nonempty (X j)]
  [gb : ∀ j, CommGroup (B j)]
  [fb : ∀ j, Fintype (B j)]
  mass : I → ℝ
  patch : ∀ j, X j → Patch (Pt S.dim) (B j) p
  perm : ∀ j, Ground r → Perm (X j)
  lab : ∀ j, P.J × Residue P.m → X j → B j
  links : ∀ j, Links (patch j)

namespace Geometry
attribute [instance] fi fx nx gb fb
variable {S} (G : Geometry S)

def family : Family (Ground r) O r p where
  I := G.I
  M := Label (Ground r) P.m
  J := P.J
  H := Residue P.m
  E := P.H
  A := S.A
  R := Parameters P.m P.t
  T := Parameters P.m P.t × Bits k
  X := G.X
  B := G.B
  dim := S.dim
  mass := G.mass
  patch := G.patch
  perm := G.perm
  lab := G.lab
  point := S.read ∘ regroup
  field := S.f
  mask := fun _ => false
  access := P.probe
  tests := tableTrial P.E P.ports P.accept P.H p
  links := G.links
  ty := P.ty
  offset := P.step

theorem tape_eq : G.family.tape = P.target := rfl

theorem loss_le (v : P.Base) (u : W P.Alphabet → Bool) :
    G.family.loss ≤ 2 * S.error v u :=
  sampler_le P.E P.ports P.accept v S.read S.f u

/-- Per-instance geometric obligations independent of the sampling law. -/
structure Valid (δ C : ℝ) : Prop where
  nn : ∀ j, 0 ≤ G.mass j
  prob : ∑ j, G.mass j = 1
  exp2 : ∀ j, ∀ a : G.B j, a*a = 1
  cov : MixtureCoverage G.mass G.patch C
  size : ∀ j x, 0 < (G.patch j x).size
  rel : ∀ j x, δ * (G.patch j x).size ≤ (G.patch j x).d
  inv : ∀ j x, Invariant (pull _ (G.patch j x).τ) (G.patch j x).code
  dist : ∀ j x, Minimum (G.patch j x).code (G.patch j x).d
  code : ∀ j x, (G.patch j x).g ∈ (G.patch j x).code
  signal : ∀ j x, (G.patch j x).g ≠ 0

theorem conditions {δ C : ℝ} {F : Finset (Fin r → ℤ)} (hF : P.Fixed F)
    (h : G.Valid δ C) : G.family.Conditions k δ translate 1 C F := by
  refine ⟨h.nn,h.prob,h.exp2,h.cov,h.size,h.rel,h.inv,h.dist,h.code,h.signal,
    fun a => ⟨le_rfl,hF a⟩,?_,fun _ _ => rfl⟩
  exact table_dominates P.E P.ports P.accept P.H p

end Geometry
end LinearTest.Draw.Plan
