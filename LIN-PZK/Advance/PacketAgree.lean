import Advance.PacketModels
import Advance.MaskFrame
import Advance.AcrossTests
/-! Pointwise comparison for two *independently repaired* cells in
the same rank. Only the old fields and shifts are compared across cells. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 120000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

namespace Scheme
open Expand.Stage
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme σ P C B S η)

variable (n : ℕ) (j : Packet.Sorts (M.D n).K) (x y : (M.D n).cnt j)
    (w : W (Controls r))

noncomputable abbrev change := M.N.twist (M.φ n) w x.1.val.val y.1.val.val (M.basis n j x) (M.basis n j y)

theorem local_agree {t : ℝ} (ht : maskCost k (rate n) t < distance r p J η)
    (hi : Path.IsIso (M.N.theta (M.φ n) w x.1.val.val y.1.val.val))
    (hf : M.N.testsAt w (field σ P C B S) t (M.φ n) x.1.val.val y.1.val.val) :
    sig k (Framing.turn ((M.D n).part j x) (M.change n j x y w)) =
      sig k ((M.D n).part j y) := by
  exact paired_frames (P:=(M.D n).part j x) (Q:=(M.D n).part j y)
    (j:=M.linkToCell n j x) (i:=M.linkToCell n j y)
    (e:=Function.Embedding.subtype (· ∈ x.1.val.val.val))
    (f:=Function.Embedding.subtype (· ∈ y.1.val.val.val))
    (F:=field σ P C B S (M.φ n))
    (U:=Path.execute (onControls σ P C B S) w (M.φ n))
    (M.N.actCenter (M.φ n) x.1.val.val) (M.N.actCenter (M.φ n) y.1.val.val)
    (M.basis n j x) (M.basis n j y) (M.change n j x y w)
    (M.N.theta (M.φ n) w x.1.val.val y.1.val.val)
    (M.N.twist_apply _ _ hi) (M.turned n j x (M.change n j x y w)) (M.models n j y)
    hf.1 hf.2 ht

end Scheme
end LinearTest.Hon.FiniteImage
