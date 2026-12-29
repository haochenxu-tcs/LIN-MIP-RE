import Advance.ExpandConcrete
import Advance.ExpandNormal
import Advance.OuterConj

/-! # Matched normalizers for the tested chart controls -/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming Decomp Equiv
open scoped Topology

theorem conj_transfer {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {v p q w σ U : ∀ i, Perm (X i)}
    (hv : Near l v p) (hq : Near l q σ) (hw : Near l q w)
    (hc : Near l (fun i => U i * v i) (fun i => w i * U i)) :
    Near l (fun i => U i * p i) (fun i => σ i * U i) := by
  have hr : Near l U U := by
    simp only [Near,invariant.self]
    exact tendsto_const_nhds
  exact ((hr.mul hv.symm).trans hc).trans ((hw.symm.trans hq).mul hr)

end LinearTest.Expand

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hπ : ∀ g, Near l (fun i => phiPerm σ P C B S i g) (fun i => (T.S i).π g))
    (hj : ∀ j, Near l (fun i => onRoots σ P C B S i j)
      (fun i => (T.S i).π (phiMark r p J j)))

include hs hc hπ hj

theorem phiNormalizes (x : Controls r) :
    T.Normalizes (fun i => onControls σ P C B S i x) := by
  constructor
  · intro z
    obtain ⟨w,hw⟩ := roots_conj σ P C B ℓ hs x z
    let g := PresentedGroup.mk (phiR r p J : Set (FreeGroup (Source r p J))) (FreeGroup.mk w)
    exact ⟨g,conj_transfer (U := fun i => onControls σ P C B S i x)
      (w := fun i => word (orient (onRoots σ P C B S i)) w)
      (hj z) (hπ g) (phiPerm_word σ P C B ℓ hs hc w) hw⟩
  · intro z
    obtain ⟨w,hw⟩ := roots_conj_inv σ P C B ℓ hs x z
    let g := PresentedGroup.mk (phiR r p J : Set (FreeGroup (Source r p J))) (FreeGroup.mk w)
    exact ⟨g,conj_transfer (U := fun i => (onControls σ P C B S i x)⁻¹)
      (w := fun i => word (orient (onRoots σ P C B S i)) w)
      (hj z) (hπ g) (phiPerm_word σ P C B ℓ hs hc w) hw⟩

theorem phiMatching (hh : 0 < h) (hl : l ≤ atTop) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0) ∧
      ∀ᶠ i in l, δ i ≤ 1/2 ∧ ∀ x,
        ExpanderMass.density ((T.S i).missed (onControls σ P C B S i x) (δ i)) ≤ δ i :=
  T.matching (fun x i => onControls σ P C B S i x)
    (phiNormalizes σ P C B ℓ hs hc hπ hj) hh hl

end LinearTest.Hon.Generate
