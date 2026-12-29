import Advance.PacketSelection
import Advance.TransMoves
import Advance.PathCharacteristic
/-! The isomorphism class used for packet grouping is preserved on
every actual matched pair, eventually for each fixed control. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

open Expand.Stage
namespace Packet
theorem rank_eq {I J Ω : Type} {p : ℕ} [Fact p.Prime] (K : I → Packet J Ω p)
    {i j : I} (e : (K i).A ≃* (K j).A) : rank K i = rank K j := by
  ext l
  exact ⟨fun ⟨a⟩ => ⟨e.symm.trans a⟩, fun ⟨a⟩ => ⟨e.trans a⟩⟩
end Packet

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J)
    (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    {h : ℝ} (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) atTop)
    {η : ℝ}

variable {ρ ε : ℕ → ℝ} (N : Path.Network T (onControls σ P C B S) ρ)
    (hG : Path.Regulated N.G ε)

theorem preserves_rank (z : Controls r) :
    ∀ᶠ i in atTop, ∀ (t : ℝ) (D : Collection σ P C B S T η i t),
      Attached σ P C B S T hG D →
      Cut.Preserves (T.S i) (field σ P C B S i) (cutoff (distance r p J η))
        (Packet.rank D.K) (onControls σ P C B S i z) (ρ i) := by
  filter_upwards [N.theta_iso [(z,true)]] with i hθ
  intro t D hD A B' hab
  obtain ⟨e,he⟩ := hθ A.val B'.val (Stage.chain_single.mpr hab)
  obtain ⟨u,_⟩ := hD.2 A
  obtain ⟨v,_⟩ := hD.2 B'
  exact Packet.rank_eq D.K (u.symm.trans (e.trans v))

end LinearTest.Hon.FiniteImage
