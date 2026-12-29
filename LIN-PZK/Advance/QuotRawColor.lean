import Advance.QuotDelta

/-! Three nonnegative tests suffice. At each root, retain on each
component the fraction of points where the whole affine word fails. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel Generate Equiv
open Expand Decomp ExpanderMass Star Pruning Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)

def rootColor (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (a : Three) (i : ℕ) (x : Pt (S i).dim) (u : H r p J) :=
  liftColor (S i).dim (S i).f (rootSeq (concrete k p σ P C) B S a u i x)

include hs in
theorem root_affine (a : Three) :
    Usual l (fun i x => AffineWord (rootColor σ P C B S a i x)) := by
  let s := rootSeq (concrete k p σ P C) B S a
  let c := fun i => liftColor (S i).dim (S i).f
  exact affine_test s c
    (Lift.addition_limit (directionMap r p J) σ P (required r p J ∪ C) B ℓ hs a)
    (full_zero B ℓ (directionMap r p J) σ P (required r p J ∪ C) hs a)
    (Lift.root_second (directionMap r p J) σ P (required r p J ∪ C) B ℓ hs a)

def testColor (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (a : Three) (i : ℕ) (x : Pt (S i).dim) : ℝ :=
  Repair.ind (¬AffineWord (rootColor σ P C B S a i x))

def ColorTests (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    {h : ℝ} (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l) : Prop :=
  ∀ a, T.Tracks (testColor σ P C B S a)

include hs hc in
theorem colorExpand (hl : l ≤ atTop) {E : Type} [Countable E]
    (F : E → ∀ i, Pt (S i).dim → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ h : ℝ, 0 < h ∧ ∃ T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l,
      Accurate σ P C B S T ∧ ColorTests σ P C B S T ∧ ∀ j, T.Tracks (F j) := by
  let N : E ⊕ Three → ∀ i, Pt (S i).dim → ℝ := Sum.elim F (testColor σ P C B S)
  have Nn : ∀ j i x, 0 ≤ N j i x := by
    rintro (j|a) i x
    · exact hn j i x
    · exact (Repair.ind_mem _).1
  have Nf : ∀ j, Tendsto (fun i => 𝔼 x, N j i x) l (𝓝 0) := by
    rintro (j|a)
    · exact hf j
    · apply Tendsto.congr' _ (root_affine σ P C B ℓ hs a)
      filter_upwards with i
      exact (Corners.ChamberSlots.avg_ind
        {x | ¬AffineWord (rootColor σ P C B S a i x)}).symm
  obtain ⟨h,hh,T,hT,hN⟩ := fullExpand σ P C B ℓ hs hc hl N Nn Nf
  exact ⟨h,hh,T,hT,fun a => hN (.inr a),fun j => hN (.inl j)⟩

variable {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hcol : ColorTests σ P C B S T) {f : ℕ → ℕ} (hf : Tendsto f atTop l)
    (A : ∀ n, (T.S (f n)).Cell)
include hcol hf in
theorem local_affine (a : Three) : Usual atTop (fun n x =>
    AffineWord (rootColor σ P C B S a (f n) (x : Cell T f A n).val)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hf.eventually (hcol a δ hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (density_nonneg _),← Corners.ChamberSlots.avg_ind]
  exact hn (A n)

end LinearTest.Hon.FiniteImage
