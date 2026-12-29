import LinearTest.RankLaw

/-! # Data and directly measurable error terms on all ranks of one instance -/
noncomputable section
namespace LinearTest.BitGame.ExternalPorts
open Filter Equiv Hamming Finset ChartsRecovery Character Parity
open scoped Topology Classical BigOperators

structure Family (K O : Type) (r p : ℕ) [Fact p.Prime] where
  I : Type
  M : Type
  J : Type
  H : Type
  E : Type
  A : Type
  R : Type
  T : Type
  X : I → Type
  B : I → Type
  [fi : Fintype I]
  [fa : Fintype A]
  [da : DecidableEq A]
  [fr : Fintype R]
  [nr : Nonempty R]
  [ft : Fintype T]
  [fx : ∀ i, Fintype (X i)]
  [nx : ∀ i, Nonempty (X i)]
  [gb : ∀ i, CommGroup (B i)]
  [fb : ∀ i, Fintype (B i)]
  dim : A → ℕ
  mass : I → ℝ
  patch : ∀ i, X i → Patch (Atom.Pt dim) (B i) p
  perm : ∀ i, K → Perm (X i)
  lab : ∀ i, J × H → X i → B i
  point : Name M J E → Perm (Atom.Pt dim)
  field : A → ZMod p
  mask : Test.W (Name M J E) → Bool
  access : R → Access M K J H
  tests : T → Test (Name M J E)
  links : ∀ i, Links (patch i)
  ty : J × H → O
  offset : ∀ ω, Fin (access ω).native.k → Fin r → ℤ

namespace Family

attribute [instance] fi fa da fr nr ft fx nx gb fb

variable {K O P : Type} [Fintype P] {r p : ℕ} [Fact p.Prime]
    (D : Family K O r p) (n : ℕ) (δ : ℝ) (b : O → P → Test.W K)
    (off : (Fin r → ℤ) → Test.W K)

def tape : Tape r O Bool where
  J := D.J × D.H
  Ω := D.R
  ty := D.ty
  ar ω := (D.access ω).native.k
  name ω j := ((chart (D.access ω)).u j).2
  off := D.offset
  accept ω z := (D.access ω).native.accept z = true

def bits (i : D.I) := table n (D.patch i) (D.lab i)

def loss := 𝔼 t, Test.pointLoss D.mask D.point D.field (D.tests t)

def geom (i : D.I) :=
  rankCost D.patch D.perm D.lab D.point D.field D.access δ D.links
    (fun j => cutMean D.tape b (ChartsRecovery.read (D.perm j)) (D.bits n j)) i

def cost (i : D.I) :=
  nativeLoss D.tape b off (ChartsRecovery.read (D.perm i)) (D.bits n i)

omit [Fintype P] in
theorem raw (h : ∀ ω k, (D.access ω).internal k = off (D.offset ω k)) (i : D.I) :
    rawLoss D.tape off (ChartsRecovery.read (D.perm i)) (D.bits n i) =
    𝔼 ω, 𝔼 x, reject (D.perm i) (D.bits n i) (chart (D.access ω)) x := by
  rw [← cost_eq]
  simp only [rawLoss,tape,inverseSlot,h,ChartsRecovery.read]

structure Conditions (c C : ℝ) (F : Finset (Fin r → ℤ)) : Prop where
  nn : ∀ i, 0 ≤ D.mass i
  prob : ∑ i, D.mass i = 1
  exp2 : ∀ i, ∀ a : D.B i, a*a = 1
  cov : MixtureCoverage D.mass D.patch C
  size : ∀ i x, 0 < (D.patch i x).size
  rel : ∀ i x, δ * (D.patch i x).size ≤ (D.patch i x).d
  inv : ∀ i x, Invariant (pull _ (D.patch i x).τ) (D.patch i x).code
  dist : ∀ i x, Minimum (D.patch i x).code (D.patch i x).d
  code : ∀ i x, (D.patch i x).g ∈ (D.patch i x).code
  signal : ∀ i x, (D.patch i x).g ≠ 0
  bound : Limited D.tape n F
  dom : Dominates p (fun ω => (D.access ω).native) D.tests c
  internal : ∀ ω k, (D.access ω).internal k = off (D.offset ω k)

end Family
end LinearTest.BitGame.ExternalPorts
