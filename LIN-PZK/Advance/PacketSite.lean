import Advance.PacketConnect
import Advance.PacketModels
import Advance.AcrossSites
/-! The untransported error on the *old* point sets. This mean has
the actual sampler law, including repetitions of an address. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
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

open BitGame.ExternalPorts
noncomputable abbrev plan (n : ℕ) := (concrete k p σ P C).pad B (M.φ n)

theorem along_action (n : ℕ) (w : W (Ground r)) :
    Path.execute (onControls σ P C B S) (Test.rename Sum.inl w) (M.φ n) =
      (Framing.motion (S (M.φ n)) w)⁻¹ := by
  unfold Path.execute Framing.motion ChartsRecovery.read
  rw [inv_inv,Test.rename_eval]
  rfl

variable (L : M.Labels)

noncomputable def site (n : ℕ) (j : Packet.Sorts (M.D n).K)
    (b : (M.plan n).J × Residue (M.plan n).m) (x : (M.D n).cnt j) : ℝ :=
  Path.siteError (Function.Embedding.subtype (· ∈ x.1.val.val.val))
    (Framing.atSite (S (M.φ n)) b) (M.localMove n j x (L n j b x))

noncomputable def siteMean (n : ℕ) : ℝ :=
  weighted (M.D n).wgt fun j =>
    𝔼 z : (M.plan n).target.Ω, 𝔼 x : (M.D n).cnt j,
      ∑ i : Fin k, M.site L n j ((M.plan n).target.name z i) x

end Scheme
end LinearTest.Hon.FiniteImage
