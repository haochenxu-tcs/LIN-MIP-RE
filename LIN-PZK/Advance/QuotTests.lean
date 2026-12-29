import Advance.QuotRestrict
import Advance.QuotConcrete
import Advance.ExpandConcrete

/-! Preserve all approximate equalities among the countable collection of
cover elements, finite root names, and finite panel words. Extra tests
are allowed at the same time and on the very same components. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
namespace LinearTest.Hon.FiniteImage
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel Generate Equiv
open Expand Decomp
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time

abbrev Index (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] :=
  PhiCover r p J ⊕ RootLabel r p J ⊕ (Σ i, groupAt r p J i) ⊕ J

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)

def sample (S : ∀ i, ((concrete k p σ P C).pad B i).Points p) :
    Index r p J → ∀ i, Perm (Pt (S i).dim)
  | .inl g => fun i => phiPerm σ P C B S i g
  | .inr (.inl j) => rootSeq (concrete k p σ P C) B S j.1 j.2
  | .inr (.inr (.inr j)) => fun i => onSymbols σ P C B S i (bitLabel r p j)
  | .inr (.inr (.inl z)) => fun i => run (concrete k p σ P C) B S z.1 i z.2

structure Accurate (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    {h : ℝ} (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l) : Prop where
  coverClose : ∀ g, Near l (fun i => phiPerm σ P C B S i g) (fun i => (T.S i).π g)
  rootClose : ∀ j, Near l (fun i => onRoots σ P C B S i j)
    (fun i => (T.S i).π (phiMark r p J j))
  coverEdit : ∀ g, T.Tracks (fun i => mismatch (phiPerm σ P C B S i g) ((T.S i).π g))
  rootEdit : ∀ j, T.Tracks (fun i =>
    mismatch (onRoots σ P C B S i j) ((T.S i).π (phiMark r p J j)))
  eqn : ∀ u v, Panel.Close l (sample σ P C B S u) (sample σ P C B S v) →
    T.Tracks (fun i => mismatch (sample σ P C B S u i) (sample σ P C B S v i))

theorem Accurate.retains {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) : Retains T (phiPerm σ P C B S) :=
  ⟨hT.coverEdit,fun g k => hT.eqn (.inl g) (.inl k)⟩

include hs hc in
theorem fullExpand (hl : l ≤ atTop) {E : Type} [Countable E]
    (F : E → ∀ i, Pt (S i).dim → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ h : ℝ, 0 < h ∧ ∃ T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l,
      Accurate σ P C B S T ∧ ∀ j, T.Tracks (F j) := by
  letI : Countable (PhiCover r p J) := phiCountable r p J
  let s := sample σ P C B S
  let Rel := {z : Index r p J × Index r p J // Panel.Close l (s z.1) (s z.2)}
  let N : E ⊕ Rel → ∀ i, Pt (S i).dim → ℝ := Sum.elim F
    (fun z i => mismatch (s z.val.1 i) (s z.val.2 i))
  have Nn : ∀ j i x, 0 ≤ N j i x := by
    rintro (j|j) i x
    · exact hn j i x
    · exact mismatch_nn _ _ _
  have Nf : ∀ j, Tendsto (fun i => 𝔼 x, N j i x) l (𝓝 0) := by
    rintro (j|j)
    · exact hf j
    · apply Tendsto.congr' _ j.property
      exact Eventually.of_forall fun i => (mismatch_distance (s j.val.1 i) (s j.val.2 i)).symm
  obtain ⟨h,hh,T,hg,hj,he,hr,hN⟩ := phiExpand σ P C B ℓ hs hc hl N Nn Nf
  exact ⟨h,hh,T,⟨hg,hj,he,hr,fun u v e => hN (.inr ⟨(u,v),e⟩)⟩,fun j => hN (.inl j)⟩

end LinearTest.Hon.FiniteImage
