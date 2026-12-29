import Advance.OuterSample
import Advance.OuterBits
import Advance.OuterImage
import Advance.OuterLimitGroup

/-! The actual sequence-dependent quotient of P §5 and its chart action. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

open OuterKit

def G₀ (S : ∀ i, ((concrete k p σ P C).pad B i).Points p) (l : Filter ℕ) :
    Subgroup (Limit (fun i => Pt (S i).dim) l) :=
  OuterKit.image (X := fun i => Pt (S i).dim) l (onRoots σ P C B S)

def wordKernel (S : ∀ i, ((concrete k p σ P C).pad B i).Points p) (l : Filter ℕ) :=
  Sofic.kernel (X := fun i => Pt (S i).dim)
    (fun n => FreeGroup.lift (onRoots σ P C B S n)) l

instance kernel_normal : (wordKernel σ P C B S l).Normal :=
  Sofic.normal (X := fun i => Pt (S i).dim) _ _

def G₀Iso (S : ∀ i, ((concrete k p σ P C).pad B i).Points p) (l : Filter ℕ) :
    (FreeGroup (Source r p J) ⧸ wordKernel σ P C B S l) ≃* G₀ σ P C B S l :=
  quotientIso (X:=fun i => Pt (S i).dim) l (onRoots σ P C B S)

include hs

theorem G₀T (hc : phiC r p J ⊆ C) : RelativeT.Property (G₀ σ P C B S l) ⊤ :=
  (phiModels σ P C B ℓ hs hc).imageT (phiT r p J)

theorem quotientT (hc : phiC r p J ⊆ C) :
    RelativeT.Property (FreeGroup (Source r p J) ⧸ wordKernel σ P C B S l) ⊤ :=
  Levi.quotient_property (G₀T σ P C B ℓ hs hc) (G₀Iso σ P C B S l).symm.toMonoidHom
    (G₀Iso σ P C B S l).symm.surjective

variable (hc : fixedC r p J ⊆ C)
include hc

theorem G₀_eq : G₀ σ P C B S l = rootImage (jointModels σ P C B ℓ hs hc).hom := by
  rw [rootImage_eq,G₀,OuterKit.image,← range_generated _ _ (FreeGroup.closure_range_of _)]
  simp only [FreeGroup.lift.of,jointGen,Models.hom_of]
  rfl

theorem G₀_normal (x : Controls r) :
    project l (fun i => onControls σ P C B S i x) ∈ (G₀ σ P C B S l).normalizer := by
  rw [G₀_eq σ P C B ℓ hs hc]
  have h := image_in (jointModels σ P C B ℓ hs hc).hom (chartLabel x)
  simp only [jointGen,Models.hom_of,OuterKit.read,onSymbols_chart] at h
  exact h

theorem G₀_action :
    ∃ α : ChartCover r →* MulAut (G₀ σ P C B S l),
      ∀ (x : Controls r) (a : G₀ σ P C B S l),
        (α (PresentedGroup.of x) a).val =
          project l (fun i => onControls σ P C B S i x) * a.val *
          (project l (fun i => onControls σ P C B S i x))⁻¹ := by
  rw [G₀_eq σ P C B ℓ hs hc]
  let f := (jointModels σ P C B ℓ hs hc).hom
  refine ⟨imageAction f,fun x a => ?_⟩
  rw [imageAction_eval]
  simp only [f,jointGen,Models.hom_of,OuterKit.read,onSymbols_chart]

theorem G₀_bit (j : J) :
    let b := project l (fun i => onBit σ P C B S i j)
    b ∈ G₀ σ P C B S l ∧ b * b = 1 ∧ ∀ a ∈ G₀ σ P C B S l, Commute b a := by
  rw [G₀_eq σ P C B ℓ hs hc]
  let f := (jointModels σ P C B ℓ hs hc).hom
  have he : project l (fun i => onBit σ P C B S i j) = f (jointGen r p J (bitLabel r p j)) :=
    ((jointModels σ P C B ℓ hs hc).hom_of _).symm
  rw [he]
  exact ⟨imageBitIn f j,imageBitSquare f j,fun _ ha => imageBitCentral f j ha⟩

end LinearTest.Hon.Generate
