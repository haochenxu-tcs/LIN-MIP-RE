import Advance.PacketPlan
import Advance.PathBack
/-! Frames on the actual copies and the same marker in both coordinate
systems. The chosen isomorphism for a component is shared by all copies. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 100000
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

variable (n : ℕ) (j : Packet.Sorts (M.D n).K)

noncomputable def basis (x : (M.D n).cnt j) :
    M.N.basis (M.φ n) x.1.val.val (Packet.Model (M.D n).K j) :=
  let e := Exists.choose ((M.aligned n).2 x.1.val)
  e.trans (Packet.frame (M.D n).K j x.1)

theorem base_key (x : (M.D n).cnt j) (b : J) :
    (M.D n).nativeLabel j x b =
      M.basis n j x (M.N.G.mark (onBit σ P C B S) (M.φ n) x.1.val.val b) := by
  exact congrArg (Packet.frame (M.D n).K j x.1)
    (((M.aligned n).2 x.1.val).choose_spec.choose_spec.1 b)

noncomputable def linkToCell (x : (M.D n).cnt j) :
    Fin ((M.D n).part j x).size → (M.T.S (M.φ n)).Space x.1.val.val :=
  ((M.aligned n).2 x.1.val).choose_spec.choose

theorem link_eq (x : (M.D n).cnt j) (i) :
    ((M.D n).part j x).link i = (M.linkToCell n j x i).val :=
  ((M.aligned n).2 x.1.val).choose_spec.choose_spec.2.1 i

theorem all_coordinates (x : (M.D n).cnt j)
    (b : twoCenter (M.N.G.L (M.φ n) x.1.val.val).H) :
    (Character.ham ((M.N.G.L (M.φ n) x.1.val.val).u b.val ∘ M.linkToCell n j x)
      (M.linkToCell n j x ∘ ((M.D n).part j x).τ (M.basis n j x b)):ℝ) /
      ((M.D n).part j x).size ≤ rate n := by
  have h := ((M.aligned n).2 x.1.val).choose_spec.choose_spec.2.2.1 b
  have he : ((M.D n).part j x).τ (M.basis n j x b) =
      ((M.D n).K x.1.val).patch.τ (((M.aligned n).2 x.1.val).choose b) := by
    exact congrArg ((M.D n).K x.1.val).patch.τ
      ((Packet.frame (M.D n).K j x.1).symm_apply_apply
        (((M.aligned n).2 x.1.val).choose b))
  exact (congrArg (fun z : Perm (Fin ((M.D n).part j x).size) =>
    (Character.ham ((M.N.G.L (M.φ n) x.1.val.val).u b.val ∘ M.linkToCell n j x)
      (M.linkToCell n j x ∘ z):ℝ) / ((M.D n).part j x).size) he).trans_le h

end Scheme
end LinearTest.Hon.FiniteImage
