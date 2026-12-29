import Advance.ControlExtend
import Advance.ControlFactor

/-! Consequences for fixed mixed relators. Ground subwords are compared
using the actually observed limit or any installed cover presentation.
The external comparison, by contrast, holds for equality in SL(3,ℤ). -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000

namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp OuterKit
open scoped Classical Topology
attribute [local irreducible] System.time
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

theorem sampled_split (w : W (Controls r)) :
    FreeGroup.lift (OuterKit.read (X:=fun i => Pt (S i).dim) l (onControls σ P C B S)) (FreeGroup.mk w) =
      ((concrete k p σ P C).presentation B ℓ).gammaHom hs (externalPart w) *
        FreeGroup.lift (OuterKit.read l (onControls σ P C B S)) (FreeGroup.mk (groundOnly w)) := by
  rw [Recovery.eval_word,Recovery.eval_word]
  exact split_controls _ _ (gamma_right σ P C B ℓ hs) (gamma_left σ P C B ℓ hs) w

include hs

theorem mixed_equal {v w : W (Controls r)}
    (he : externalPart v = externalPart w)
    (hg : Tower.EqualAtLimit l (onControls σ P C B S) (groundOnly v) (groundOnly w)) :
    Tower.EqualAtLimit l (onControls σ P C B S) v w := by
  apply Tower.equal_iff.mpr
  rw [sampled_split σ P C B ℓ hs v,sampled_split σ P C B ℓ hs w,he,Tower.equal_iff.mp hg]

theorem mixed_returns {w : W (Controls r)}
    (he : externalPart w = 1)
    (hg : Tower.Returns l (onControls σ P C B S) (groundOnly w)) :
    Tower.Returns l (onControls σ P C B S) w := by
  apply Tower.returns_iff.mpr
  rw [sampled_split σ P C B ℓ hs w,he,map_one,one_mul,Tower.returns_iff.mp hg]

theorem external_equal {v w : W AnchorSet}
    (he : word (orient Subtype.val) v = word (orient Subtype.val) w) :
    Tower.EqualAtLimit l (onControls σ P C B S) (rename Sum.inr v) (rename Sum.inr w) := by
  apply mixed_equal σ P C B ℓ hs
  · rwa [externalPart_external,externalPart_external]
  · rw [groundOnly_external,groundOnly_external,Tower.equal_iff]

theorem external_returns {w : W AnchorSet}
    (he : word (orient Subtype.val) w = 1) :
    Tower.Returns l (onControls σ P C B S) (rename Sum.inr w) := by
  apply mixed_returns σ P C B ℓ hs
  · rwa [externalPart_external]
  · rw [groundOnly_external,Tower.returns_iff,Recovery.eval_word,word]

theorem joined_equal (hm : fixedC r p J ⊆ C ∨ chartList r ⊆ P.chart)
    {v w : W (Controls r)} (he : externalPart v = externalPart w)
    (hg : chartCode (groundOnly v) = chartCode (groundOnly w)) :
    Tower.EqualAtLimit l (onControls σ P C B S) v w :=
  mixed_equal σ P C B ℓ hs he (Tower.model_equal (controls_model σ P C B ℓ hs hm) hg)

theorem joined_returns (hm : fixedC r p J ⊆ C ∨ chartList r ⊆ P.chart)
    {w : W (Controls r)} (he : externalPart w = 1)
    (hg : chartCode (groundOnly w) = 1) :
    Tower.Returns l (onControls σ P C B S) w :=
  mixed_returns σ P C B ℓ hs he (Tower.model_returns (controls_model σ P C B ℓ hs hm) hg)

end LinearTest.Hon.Generate
