import Advance.PacketNodes
import Advance.MaskStep
/-! Every numbered copy realizes the old field, in the common model
of its rank, with a uniform discrepancy for *every* central shift. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 105000
set_option Elab.async false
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

variable (n : ℕ) (j : Packet.Sorts (M.D n).K) (x : (M.D n).cnt j)

noncomputable abbrev localMove (a : Packet.Model (M.D n).K j) :=
  (M.N.G.L (M.φ n) x.1.val.val).u ((M.basis n j x).symm a).val

noncomputable abbrev localHue (z : (M.T.S (M.φ n)).Space x.1.val.val) :=
  field σ P C B S (M.φ n) z.val

theorem models :
    Models ((M.D n).part j x) (M.linkToCell n j x) (M.localHue n j x)
      (M.localMove n j x) (distance r p J η) (rate n) := by
  have h := (M.D n).ok x.1.val
  have hu := ((M.aligned n).2 x.1.val).choose_spec.choose_spec.2.2.2
  refine ⟨h.size,h.distance,Packet.invariant _ _ j x h.inv,h.minimum,h.member,
    hu.1,hu.2,?_,?_⟩
  · have eq : M.localHue n j x ∘ M.linkToCell n j x =
        field σ P C B S (M.φ n) ∘ ((M.D n).part j x).link := by
      funext i
      exact congrArg (field σ P C B S (M.φ n)) (M.link_eq n j x i).symm
    exact (congrArg (fun v => (Character.ham v ((M.D n).part j x).g:ℝ) /
      ((M.D n).part j x).size) eq).trans_le h.color
  · intro a
    have hs := M.all_coordinates n j x ((M.basis n j x).symm a)
    exact (congrArg (fun v =>
      (Character.ham (M.localMove n j x a ∘ M.linkToCell n j x)
       (M.linkToCell n j x ∘ ((M.D n).part j x).τ v):ℝ) / ((M.D n).part j x).size)
      ((M.basis n j x).apply_symm_apply a).symm).trans_le hs

theorem turned (u : MulAut (Packet.Model (M.D n).K j)) :
    Models (Framing.turn ((M.D n).part j x) u) (M.linkToCell n j x) (M.localHue n j x)
      (fun a => M.localMove n j x (u.symm a)) (distance r p J η) (rate n) := by
  have h := M.models n j x
  exact ⟨h.size,h.dist,Framing.turn_inv _ _ h.inv,h.min,h.mem,h.lower,h.upper,h.color,
    fun a => h.shift (u.symm a)⟩

end Scheme
end LinearTest.Hon.FiniteImage
