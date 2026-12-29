import Advance.LineConcrete
import Advance.UnitAtSite
import Advance.UnitSite

/-! On the same original readout, every sequence of literal site addresses
admits an approximation by the shift algebra on its repaired extension. -/
noncomputable section
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Path Expand Matrix
open scoped Classical Topology Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 105000
attribute [local irreducible] System.time System.span
attribute [local instance high] LinearTest.Path.Network.pointDecEq

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    {Γ I : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {T : Tower a h (fun i => Pt (S i).dim) l} {δ η : ℕ → ℝ}
    (N : Network T (onControls σ P C B S) δ) (hG : Regulated N.G η)
    {u : ℕ → ℕ} {ε : ℕ → ℝ} (R' : N.Sheet hG (onBit σ P C B S) u ε)
    (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto u atTop l)
    (hz : Path.Represents N.G (onBit σ P C B S))

include hs he ht hr hz in
theorem address_fixed
    (b : ∀ i, ((concrete k p σ P C).pad B (u i)).J ×
      Residue ((concrete k p σ P C).pad B (u i)).m) :
    ∃ D : ∀ i, Matrix (N.Extended hG (onBit σ P C B S) R' i)
      (N.Extended hG (onBit σ P C B S) R' i) ℂ,
      (∀ i, D i ∈ N.algebraAt hG (onBit σ P C B S) R' i) ∧
      Tendsto (fun i => Internal.delta
        (pointColumns (Store.move (T.S (u i)) (R' i) (Framing.atSite (S (u i)) (b i))))
        (D i)^2) atTop (𝓝 0) := by
  haveI : ∀ i, Nonempty (Pt (S i).dim) := by
    intro i
    apply Fintype.card_pos_iff.mp
    have h := hs.positive i
    unfold Atom.N at h
    exact_mod_cast h
  let z := onBit σ P C B S
  let j : ℕ → J := fun i => (B.e (u i)).symm (b i).1
  let g := fun i => Draw.offset (b i).2
  let s := N.markedUnit hG z R' j
  exact (external_fixed σ P C B ℓ hs N hG z R' he ht hr s
    (fun i => (N.marked_sign hG z R' j i).2)
    (fun i => (N.marked_sign hG z R' j i).1) g).elim
    (fun M hm => N.address_packet hG z R' ht hr he hz j
    (fun i => Framing.outside (S (u i)) (b i).2)
    (fun i => (S (u i)).external (g i))
    (fun i => Framing.atSite (S (u i)) (b i))
    (fun i => original_address σ P C B (S:=S) (u i) (b i))
    (fun i => original_offset σ P C B (S:=S) (u i) (b i).2) M hm.1 hm.2)

end LinearTest.Hon.Generate
