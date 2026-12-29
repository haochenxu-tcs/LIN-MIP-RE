import Advance.LineReduction
import Advance.UnitAddress
import Advance.OuterBits
import Recovery.FrUniform

/-! The address formula for a varying pair of a bit and a residue.
Bit names are transported through the supplied instance bijection. -/
noncomputable section
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Path Expand Matrix
open scoped Classical Topology Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 420000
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

theorem original_bit (i : ℕ) (j : (B.plan i).J) :
    onBit σ P C B S i ((B.e i).symm j) = Framing.nativeBit (S i) j := by
  change Framing.nativeBit (S i) (B.e i ((B.e i).symm j)) = _
  rw [Equiv.apply_symm_apply]

theorem original_address (i : ℕ)
    (b : ((concrete k p σ P C).pad B i).J × Residue ((concrete k p σ P C).pad B i).m) :
    Framing.atSite (S i) b =
      (Framing.outside (S i) b.2 * onBit σ P C B S i ((B.e i).symm b.1) *
        (Framing.outside (S i) b.2)⁻¹)⁻¹ := by
  rw [original_bit]
  exact Framing.site_formula _ _ _

theorem original_offset (i : ℕ) (s : Residue ((concrete k p σ P C).pad B i).m) :
    Framing.outside (S i) s = 1 ∨ Framing.outside (S i) s = (S i).external (Draw.offset s) := by
  unfold Framing.outside
  split <;> simp

end LinearTest.Hon.Generate
