import Advance.PathNetwork
import Advance.PathBounds
import Advance.ControlModels
import Advance.ControlWords
import Advance.QuotTests

/-! # A coherent network on the actual near-perfect readout -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Hamming Atom
open Generate Draw Test Words BitGame Parity
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) {f : ℕ → ℕ}

include hT in
theorem Accurate.refinePaths {W : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (w : Path.Refines T W) : Accurate σ P C B S W := by
  refine ⟨?_,?_,?_,?_,fun u v e => w.tracks (hT.eqn u v e)⟩
  · simp_rw [w.same]
    exact hT.coverClose
  · simp_rw [w.same]
    exact hT.rootClose
  · simp_rw [w.same]
    exact fun g => w.tracks (hT.coverEdit g)
  · simp_rw [w.same]
    exact fun j => w.tracks (hT.rootEdit j)

include hs hc in
theorem readoutPaths (hl : l ≤ atTop) {E : Type} [Countable E]
    (F : E → ∀ i, Pt (S i).dim → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ h : ℝ, 0 < h ∧ ∃ (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l)
      (δ η : ℕ → ℝ) (N : Path.Network T (onControls σ P C B S) δ),
      Accurate σ P C B S T ∧ (∀ j, T.Tracks (F j)) ∧ Path.Regulated N.G η := by
  obtain ⟨h,hh,T,ht,hf'⟩ := fullExpand σ P C B ℓ hs hc hl F hn hf
  let V := Path.execute (X:=fun i => Pt (S i).dim) (onControls σ P C B S)
  have hn : ∀ w, T.Normalizes (V w) :=
    phiWordNormalizes σ P C B ℓ hs hc ht.coverClose ht.rootClose
  obtain ⟨W,hw,hc'⟩ := Path.control_costs T hl V hn
  have hW := ht.refinePaths σ P C B hw
  obtain ⟨δ,hm⟩ := phiPaths σ P C B ℓ hs hW.coverClose hW.rootClose hc hh hl
  letI : Countable (PhiCover r p J) := phiCountable r p J
  obtain ⟨G,η,hG⟩ := Path.regulated W (phiT r p J) (phiMark_generates r p J) hh hl
  exact ⟨h,hh,W,δ,η,⟨G,phiMark_generates r p J,hm,hc'⟩,hW,fun j => hw.tracks (hf' j),hG⟩

end LinearTest.Hon.FiniteImage
