import Advance.ControlGamma

/-! The actual observed external control letters are recovered from the
reserved anchor branch. Every external element, even a varying sequence
of elements of the finite quotients, commutes in the limit with the
entire native ground alphabet. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 260000

namespace LinearTest.Hon
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Topology
attribute [local irreducible] System.time

namespace System
open Generate.OuterKit
variable {r k p : ℕ} [Fact p.Prime] {J O H : Type} [Fintype J] [Fintype H]
    (A : System r k J H) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData (A.pad B) p}
    {S : ∀ i, (A.pad B i).Points p} {d : ℕ → ℝ}
    (hs : (A.presentation B ℓ).Readout R l S d)

theorem effectiveAnchor (a : AnchorSet) (i : ℕ) :
    (A.presentation B ℓ).name i a.val = translate (B.e i) (extName a) := by
  change reserveName A.time (H ⊕ Key (Outer r J H)) (B.plan i) a.val = _
  rw [reserveName, dif_pos a.property]
  rfl

include hs in
theorem external_letter (a : AnchorSet) :
    project l (fun i => A.letters B S i (extName a)) =
      (A.presentation B ℓ).gammaHom hs a.val := by
  have h := (A.presentation B ℓ).gamma_anchor hs a (fun _ => rfl)
  simp only [effectiveAnchor] at h
  exact h

theorem external_control (hA : A.ExternalSplit) (g : Ground r)
    (x : ∀ i, GroupAt (A.pad B i).m) :
    Commute ((A.presentation B ℓ).externalHom hs x)
      (project l (fun i => A.letters B S i (chartName g))) := by
  obtain ⟨b,hb,he⟩ := A.external_uniform B ℓ hs hA g
  let y := fun i => (S i).external (x i)
  let z := fun i => (S i).native (some (.inl g))
  change project l y * project l z = project l z * project l y
  rw [← map_mul,← map_mul,project_iff]
  refine squeeze_zero (fun i => Hamming.invariant.nonneg _ _) (fun i => ?_) hb
  rw [← disagreement_d]
  exact he i (x i)

end System

namespace Generate
open OuterKit
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

theorem gamma_right (a : AnchorSet) :
    read (X:=fun i => Pt (S i).dim) l (onControls σ P C B S) (.inr a) =
      ((concrete k p σ P C).presentation B ℓ).gammaHom hs a.val :=
  (concrete k p σ P C).external_letter B ℓ hs a

theorem gamma_left (x : Ground r) (g : Gamma) :
    Commute (((concrete k p σ P C).presentation B ℓ).gammaHom hs g)
      (read (X:=fun i => Pt (S i).dim) l (onControls σ P C B S) (.inl x)) :=
  (concrete k p σ P C).external_control B ℓ hs (concrete_split σ P C) x
    (fun i => reduction ((concrete k p σ P C).pad B i).m g)

end Generate
end LinearTest.Hon
