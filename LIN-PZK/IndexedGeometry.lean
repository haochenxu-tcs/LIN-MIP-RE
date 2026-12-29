import IndexedTape

/-!
## Geometric errors and the native loss of the indexed sampler

The ranks refer to the same assignment of permutations and field values
as the actual emitted tests. Neither a lower bound on individual rank
weights nor a choice of chart tables enters the hypotheses. The rank
selected at each index works for the joint predicate and all the cuts.
-/
noncomputable section
namespace PZK.IndexedTape.Plan
open LinearTest LinearTest.ChartsRecovery LinearTest.Table8
  LinearTest.Parity LinearTest.Draw LinearTest.BitGame LinearTest.BitGame.ExternalPorts
  LinearTest.Test LinearTest.Atom LinearTest.Character Equiv Finset Filter
open scoped BigOperators Classical Topology

section
variable {K F H : Type} {p n : ℕ}

/-- Point and field data for a fixed indexed sampler. -/
structure Points (P : Plan K F n) (H : Type) (p : ℕ) where
  A : Type
  [finite : Fintype A]
  [dec : DecidableEq A]
  dim : A → ℕ
  f : A → ZMod p
  point : IndexedTape.Letter K F H → Perm (Pt dim)
  mask : W (IndexedTape.Letter K F H) → Bool

attribute [instance] Points.finite Points.dec

variable {P : Plan K F n} [Fact p.Prime] (S : P.Points H p)

/-- Measured point loss on exactly the fair tape of the sampler. -/
def Points.loss {t : ℕ} (e : Bits t ≃ P.source.Ω) :=
  𝔼 z, pointLoss S.mask S.point S.f (P.fair e H p z)

structure Geometry where
  I : Type
  X : I → Type
  B : I → Type
  [fi : Fintype I]
  [fx : ∀ i, Fintype (X i)]
  [nx : ∀ i, Nonempty (X i)]
  [gb : ∀ i, CommGroup (B i)]
  [fb : ∀ i, Fintype (B i)]
  mass : I → ℝ
  patch : ∀ i, X i → Patch (Pt S.dim) (B i) p
  perm : ∀ i, Ground 8 → Perm (X i)
  lab : ∀ i, Key K × F → X i → B i
  links : ∀ i, Links (patch i)

namespace Geometry
attribute [instance] fi fx nx gb fb
variable {S} (G : Geometry S)

def family : Family (Ground 8) Style 8 p where
  I := G.I
  M := Motion F
  J := Key K
  H := F
  E := H
  A := S.A
  R := P.source.Ω
  T := P.Random
  X := G.X
  B := G.B
  dim := S.dim
  mass := G.mass
  patch := G.patch
  perm := G.perm
  lab := G.lab
  point := S.point
  field := S.f
  mask := S.mask
  access := P.access
  tests := P.tests H p
  links := G.links
  ty := P.target.ty
  offset := P.target.off

theorem tape_eq : G.family.tape = P.target := rfl

theorem loss_eq {t : ℕ} (e : Bits t ≃ P.source.Ω) : G.family.loss = S.loss e :=
  (P.fair_law e H p (pointLoss S.mask S.point S.f)).symm

/-- Conditions on the patch data for an individual instance. -/
structure Valid (δ C : ℝ) : Prop where
  nn : ∀ i, 0 ≤ G.mass i
  prob : ∑ i, G.mass i = 1
  exp2 : ∀ i, ∀ a : G.B i, a*a = 1
  cov : MixtureCoverage G.mass G.patch C
  size : ∀ i x, 0 < (G.patch i x).size
  rel : ∀ i x, δ * (G.patch i x).size ≤ (G.patch i x).d
  inv : ∀ i x, Invariant (pull _ (G.patch i x).τ) (G.patch i x).code
  dist : ∀ i x, Minimum (G.patch i x).code (G.patch i x).d
  code : ∀ i x, (G.patch i x).g ∈ (G.patch i x).code
  signal : ∀ i x, (G.patch i x).g ≠ 0

theorem conditions {δ C : ℝ} (h : G.Valid δ C) :
    G.family.Conditions (n*101) δ translate 1 C shifts :=
  ⟨h.nn,h.prob,h.exp2,h.cov,h.size,h.rel,h.inv,h.dist,h.code,h.signal,
    P.target_limited,P.dominates H p,fun _ _ => rfl⟩

def bits (i : G.I) : P.target.J → G.X i → Bool :=
  table (n*101) (G.patch i) (G.lab i)

def repairError := weighted G.mass (fun i => repairMean (G.patch i) S.f)

def accessError := weighted G.mass (fun i =>
  𝔼 a, ExternalPorts.displacement (G.patch i) (G.perm i) (G.lab i) S.point (P.access a))

def pathErrorMean := weighted G.mass (fun i =>
  𝔼 a, 𝔼 x, pathError (G.patch i) (G.perm i) (G.links i) (chart (P.access a)) x)

def cutError := weighted G.mass (fun i =>
  cutMean P.target (fun o => guardWord (layout o)) (ChartsRecovery.read (G.perm i)) (G.bits i))

def relationError (w : Law (ground 8)) := weighted G.mass (fun i => relCost w (G.perm i))

theorem costs (δ : ℝ) :
    weighted G.family.mass (G.family.geom (n*101) δ (fun o => guardWord (layout o))) =
      G.repairError + G.accessError + G.pathErrorMean / δ + G.cutError := by
  simp only [repairError,accessError,pathErrorMean,cutError,weighted,Family.geom,rankCost,
    mul_add,sum_add_distrib,← mul_div_assoc,← sum_div]
  rfl

end Geometry
end

section
variable {K F H : ℕ → Type} {p n : ℕ} [Fact p.Prime] {l : Filter ℕ}
    (P : ∀ i, Plan (K i) (F i) n) (S : ∀ i, (P i).Points (H i) p)
    (G : ∀ i, Geometry (S i))

/-- Weighted errors are allowed to depend on the instance, with no
pointwise decay assumption on ranks of vanishing weight. -/
structure Fits (δ C : ℝ) (l : Filter ℕ) : Prop where
  valid : ∀ i, (G i).Valid δ C
  repair : Tendsto (fun i => (G i).repairError) l (𝓝 0)
  access : Tendsto (fun i => (G i).accessError) l (𝓝 0)
  path : Tendsto (fun i => (G i).pathErrorMean) l (𝓝 0)
  cuts : Tendsto (fun i => (G i).cutError) l (𝓝 0)
  laws : ∀ w, Tendsto (fun i => (G i).relationError w) l (𝓝 0)

/-- A common rank for the action laws, predicates and all invariance checks. -/
theorem native_sequence {t : ℕ → ℕ} (e : ∀ i, Bits (t i) ≃ (P i).source.Ω)
    {δ C : ℝ} (hl : l ≤ atTop) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (he : Tendsto (fun i => (S i).loss (e i)) l (𝓝 0))
    (h : Fits P S G δ C l) :
    ∃ j : ∀ i, (G i).I, (∀ i, 0 < (G i).mass (j i)) ∧
      Laws (ground 8) (fun i => (G i).perm (j i)) l ∧
      Tendsto (fun i => nativeLoss (P i).target (fun o => guardWord (layout o)) translate
        (ChartsRecovery.read ((G i).perm (j i))) ((G i).bits (j i))) l (𝓝 0) := by
  have hp : Tendsto (fun i => (G i).family.loss) l (𝓝 0) := by
    exact (funext (fun i => (G i).loss_eq (e i))).symm ▸ he
  have hg : Tendsto (fun i => weighted (G i).family.mass
      ((G i).family.geom (n*101) δ (fun o => guardWord (layout o)))) l (𝓝 0) := by
    simp only [Geometry.costs]
    simpa only [zero_div,add_zero] using
      (((h.repair.add h.access).add (h.path.div_const δ)).add h.cuts)
  exact simultaneous (fun i => (G i).family) (n*101) (fun o => guardWord (layout o))
    translate (ground 8) hl h2 hd hd' hc (fun i => (G i).conditions (h.valid i)) hp hg h.laws

end
end PZK.IndexedTape.Plan
