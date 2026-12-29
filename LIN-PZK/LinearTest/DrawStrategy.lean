import LinearTest.DrawStructure
import LinearTest.DrawCommon

/-! # The actual parity game, point readout and common-period implication

The hypotheses on the structural subroutine concern syntax, coverage of
specified raw words and their names only. The analytic premises remain
explicit. A candidate geometry is supplied *after* extracting the points.
The target joint law, in contrast, depends only on the input queries. -/
noncomputable section
namespace LinearTest.Draw.Plan
open Finset Filter Parity Test BitGame ExternalPorts ChartsRecovery Atom Equiv
open scoped BigOperators Classical Topology Matrix

attribute [local instance] gamma_countable
variable {r k L p : ℕ} {O : Type} (P : ℕ → Plan r k O)

/-- The unexpanded finite presentation and its point selector. -/
structure Presentation (L : ℕ) where
  D : Type
  K : Type
  [finite : Fintype D]
  name : ∀ i, Gamma → (P i).Native
  inner : D → ∀ i, (P i).Native
  g : K → ∀ i, (P i).Native
  mark : K
  u : ∀ i, W (P i).Alphabet → Bool
  v : ∀ i, (P i).Base
  internal : ∀ i, (P i).Internal (v i)
  bounded : ∀ i z, Test.Bounded k (2*L+3) (v i z)
  names : ∀ i j, used (u i) (v i) (.inl j) ∨ (P i).ArithmeticName j → ∃ a, inner a i = j
  central : ∀ a, Commutes v (fun i => .inl (g mark i)) (fun i => .inl (g a i))
  moves : ∀ a, Moves v (fun j i => .inl (g j i)) (fun i => .inl (inner a i))
  anchor : ∀ a ∈ Set.range choose,
    Moves v (fun j i => .inl (g j i)) (fun i => .inl (name i a))

attribute [instance] Presentation.finite

namespace Presentation
variable {P} (D : Presentation P L) [Fact p.Prime]

def y (i) : (P i).Alphabet := .inl (D.g D.mark i)

def tests (i) := (P i).full (D.name i) (D.v i)
def verifier (p : ℕ) [Fact p.Prime] (i) := Test.game p k (2*L+3) (D.tests i) (D.y i)

theorem arity (i : ℕ) : Game.ArityFour (D.verifier p i) := Test.arity _ _ _ _ _

theorem width {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F)
    (hL : Draw.width F ≤ L) (i) :
    ∀ z, Test.Bounded k (2*L+3) (D.tests i z) :=
  (P i).full_bounded _ _ (hF i) hL (D.bounded i)

abbrev MatrixData (P : ℕ → Plan r k O) (p : ℕ) [Fact p.Prime] :=
  ∀ i, ReflectSL.Native (P i).Alphabet p

def small (R : MatrixData P p) :=
  Tendsto (fun i => ReflectSL.error (R i) (fun z => compile p (D.y i) (D.tests i z)))
    atTop (𝓝 0)

def unitary (R : MatrixData P p) (j : D.K) (i : ℕ) :=
  ReflectSL.unitary (R i) (.inl (D.g j i))

def size (R : MatrixData P p) (i : ℕ) : ℝ := @Fintype.card (R i).n (R i).finite

structure Readout (R : MatrixData P p) (l : Filter ℕ) (S : ∀ i, (P i).Points p)
    (d : ℕ → ℝ) : Prop where
  positive : ∀ i, 0 < N (S i).dim
  dimension : Tendsto (fun i => (N (S i).dim - size R i) / size R i) l (𝓝 0)
  decay : Tendsto d l (𝓝 0)
  product : ∀ i a b, disagreement ((S i).external a * (S i).external b)
    ((S i).external (a*b)) ≤ 45 * (d i)^2
  offsets : ∀ i a b, disagreement ((S i).external (offset a) * (S i).external (offset b))
    ((S i).external (offset (a+b))) ≤ 45 * (d i)^2
  signal : ∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (S i).dim (S i).f)
  allLoss : Tendsto (fun i => 𝔼 z, pointLoss (D.u i) (S i).read (S i).f (D.tests i z))
    l (𝓝 0)
  loss : Tendsto (fun i => (S i).error (D.v i) (D.u i)) l (𝓝 0)
  comm : ∀ j : ∀ i, (P i).Native,
    (∀ i, used (D.u i) ((P i).remaining (D.v i)) (.inl (j i))) →
    (∀ a ∈ Set.range choose,
      Commutes D.v (fun i => .inl (D.name i a)) (fun i => .inl (j i))) →
    ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i s,
      disagreement ((S i).external s * (S i).native (j i))
        ((S i).native (j i) * (S i).external s) ≤ b i

theorem strategy_points (ht : RelativeT.Property Gamma ⊤)
    {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F) (hL : Draw.width F ≤ L)
    (B : ∀ i, Game.Strategy (D.verifier p i))
    (hB : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ R : MatrixData P p, D.small R ∧
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
      ∀ (l : Filter ℕ), l ≤ atTop →
      ∀ H : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i M, M ∈ H i → Mᴴ ∈ H i) →
        Frame.Represents l H (D.unitary R) →
        ∃ (S : ∀ i, (P i).Points p) (d : ℕ → ℝ), D.Readout R l S d := by
  obtain ⟨R,he,hr⟩ := anchored_points (p := p) (I := fun i => (P i).Native)
    (m := fun i => (P i).m) (t := fun i => suffix (P i).t k)
    (n := k) (L := 2*L+3) ht (fun i => (P i).pos) D.name D.inner D.g D.mark D.u
    (fun i => (P i).remaining (D.v i)) (by omega)
    (fun i => (P i).bounded _ (hF i) hL (D.bounded i))
    (fun i j hj => D.names i j ((P i).live _ _ _ hj))
    (fun a => carry_commutes (P := P) (D.central a))
    (fun a => carry_moves (P := P) (D.moves a))
    (fun a ha => carry_moves (P := P) (D.anchor a ha))
    (fun i => (P i).E) (fun i => (P i).sites _ (D.internal i)) B hB
  refine ⟨R,he,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro l hl H hstar hrep
  obtain ⟨A,ft,de,dim,f,Q,T,d,hN,hdim,hd,hmul,hoff,hcolor,ha,hv,hcomm⟩ :=
    hr l hl H hstar hrep
  let S : ∀ i, (P i).Points p := fun i =>
    { A := A i, finite := ft i, dec := de i, dim := dim i, f := f i, native := Q i, external := T i }
  exact ⟨S,d,hN,hdim,hd,hmul,hoff,hcolor,ha,hv,fun j hj hc =>
    hcomm j hj (fun a ha => carry_commutes (P := P) (hc a ha))⟩

theorem strategy_tables [Fintype O] (ht : RelativeT.Property Gamma ⊤)
    (h2 : (2 : ZMod p) ≠ 0)
    {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F) (hL : Draw.width F ≤ L)
    (B : ∀ i, Game.Strategy (D.verifier p i))
    (hB : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ R : MatrixData P p, D.small R ∧
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
      ∀ (l : Filter ℕ), l ≤ atTop →
      ∀ H : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i M, M ∈ H i → Mᴴ ∈ H i) →
        Frame.Represents l H (D.unitary R) →
        ∃ (S : ∀ i, (P i).Points p) (d : ℕ → ℝ), D.Readout R l S d ∧
          ∀ (V : O → Shape r) (G : ∀ i, Geometry (S i)) (δ C : ℝ),
            0 < δ → δ ≤ 1 → 0 ≤ C → Fits P V S G δ C l →
            ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i))
              (f : ∀ i, Tape.Tables V (P i).target (M i)),
              Tendsto (fun i => joint V (P i).target (M i) (f i)) l (𝓝 0) := by
  obtain ⟨R,he,hr⟩ := D.strategy_points ht hF hL B hB
  refine ⟨R,he,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro l hl H hstar hrep
  obtain ⟨S,d,hS⟩ := hr l hl H hstar hrep
  refine ⟨S,d,hS,?_⟩
  intro V G δ C hd hd' hc hg
  exact point_tables P V S G ht hl h2 hd hd' hc hF D.v D.u hS.loss hg

end Presentation
end LinearTest.Draw.Plan
