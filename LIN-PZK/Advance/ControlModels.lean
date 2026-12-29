import Advance.ControlLimits
import Advance.ExpandControls
import Advance.OuterG0

/-! Composition and return on the actual readout. Equalities are taken
in the observed limit or proved from relations in the sampled cover.
No test of arbitrary words in the target matrix group is assumed. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

namespace LinearTest.Expand.Tower
open Hon.Generate.OuterKit Test Words Decomp Filter Atom Equiv Hamming ExpanderMass
open scoped Classical Topology

variable {Γ I D : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {U : ∀ i, D → Perm (X i)} {δ : ℕ → ℝ}
    {R : Set (FreeGroup D)} {v w : W D}

theorem equal_iff :
    EqualAtLimit l U v w ↔
      FreeGroup.lift (read l U) (FreeGroup.mk v) =
      FreeGroup.lift (read l U) (FreeGroup.mk w) := by
  rw [read_equal]
  simp only [Recovery.eval_word]
  rfl

theorem returns_iff :
    Returns l U w ↔ FreeGroup.lift (read l U) (FreeGroup.mk w) = 1 := by
  rw [read_one]
  simp only [Recovery.eval_word]
  rfl

theorem model_equal (m : Models R U l)
    (e : PresentedGroup.mk R (FreeGroup.mk v) = PresentedGroup.mk R (FreeGroup.mk w)) :
    EqualAtLimit l U v w := by
  rw [equal_iff,read_equal]
  exact m.equal e

theorem model_returns (m : Models R U l)
    (e : PresentedGroup.mk R (FreeGroup.mk w) = 1) : Returns l U w := by
  rw [returns_iff,read_one]
  have ht := m.equal (e.trans (map_one (PresentedGroup.mk R)).symm)
  simpa only [map_one] using ht

theorem Matching.same_observed (hm : T.Matching U δ)
    (e : FreeGroup.lift (read l U) (FreeGroup.mk v) =
      FreeGroup.lift (read l U) (FreeGroup.mk w)) :
    Tendsto (fun i => density ((T.S i).disagree (U i) (δ i) v w)) l (𝓝 0) :=
  hm.disagree (equal_iff.mpr e)

theorem Matching.return_observed (hm : T.Matching U δ)
    (e : FreeGroup.lift (read l U) (FreeGroup.mk w) = 1) :
    Tendsto (fun i => density ((T.S i).noReturn (U i) (δ i) w)) l (𝓝 0) :=
  hm.noReturn (returns_iff.mpr e)

theorem Matching.same_cover (hm : T.Matching U δ) (m : Models R U l)
    (e : PresentedGroup.mk R (FreeGroup.mk v) = PresentedGroup.mk R (FreeGroup.mk w)) :
    Tendsto (fun i => density ((T.S i).disagree (U i) (δ i) v w)) l (𝓝 0) :=
  hm.disagree (model_equal m e)

theorem Matching.return_cover (hm : T.Matching U δ) (m : Models R U l)
    (e : PresentedGroup.mk R (FreeGroup.mk w) = 1) :
    Tendsto (fun i => density ((T.S i).noReturn (U i) (δ i) w)) l (𝓝 0) :=
  hm.noReturn (model_returns m e)

end LinearTest.Expand.Tower

namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp ExpanderMass
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hπ : ∀ g, Near l (fun i => phiPerm σ P C B S i g) (fun i => (T.S i).π g))
    (hj : ∀ j, Near l (fun i => onRoots σ P C B S i j)
      (fun i => (T.S i).π (phiMark r p J j)))

abbrev chartCode (w : W (Controls r)) : ChartCover r :=
  PresentedGroup.mk (chartR r : Set (FreeGroup (Controls r))) (FreeGroup.mk w)

include hs

theorem controls_model (hm : fixedC r p J ⊆ C ∨ chartList r ⊆ P.chart) :
    OuterKit.Models (X:=fun i => Pt (S i).dim)
      (chartR r : Set (FreeGroup (Controls r))) (onControls σ P C B S) l :=
  hm.elim (chartModels σ P C B ℓ hs) (chartModels_of_list σ P C B ℓ hs)

include hπ hj in
theorem phiPaths (hc : phiC r p J ⊆ C) (hh : 0 < h) (hl : l ≤ atTop) :
    ∃ δ : ℕ → ℝ, T.Matching (onControls σ P C B S) δ := by
  obtain ⟨δ,hp,hd,hs'⟩ := phiMatching σ P C B ℓ hs hc hπ hj hh hl
  exact ⟨δ,hp,hd,hs'⟩

include hπ hj in
theorem phiReturns (hc : phiC r p J ⊆ C) (hh : 0 < h) (hl : l ≤ atTop)
    (hm : fixedC r p J ⊆ C ∨ chartList r ⊆ P.chart) :
    ∃ δ : ℕ → ℝ, T.Matching (onControls σ P C B S) δ ∧
      (∀ v w, chartCode (r:=r) v = chartCode w →
        Tendsto (fun i => density ((T.S i).disagree (onControls σ P C B S i) (δ i) v w)) l (𝓝 0)) ∧
      (∀ w, chartCode (r:=r) w = 1 →
        Tendsto (fun i => density ((T.S i).noReturn (onControls σ P C B S i) (δ i) w)) l (𝓝 0)) := by
  obtain ⟨δ,hδ⟩ := phiPaths σ P C B ℓ hs hπ hj hc hh hl
  have m := controls_model σ P C B ℓ hs hm
  exact ⟨δ,hδ,fun _ _ => hδ.same_cover m,fun _ => hδ.return_cover m⟩

end LinearTest.Hon.Generate
