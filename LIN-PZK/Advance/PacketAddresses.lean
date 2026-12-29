import Advance.PathDirectPort
import Advance.UnitConcrete
/-! Every moving external address is approximated by the same shift
algebra. Diagonal selection yields a single label per site and cell
with vanishing error for the whole actual query distribution. -/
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

attribute [local instance high] LinearTest.Path.Network.pointDecEq

theorem addresses {ℓ : ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R atTop S d) :
    ∃ L : M.Labels, Tendsto (M.siteMean L) atTop (𝓝 0) := by
  haveI : ∀ i, Nonempty (Pt (S i).dim) := fun i => by
    apply Fintype.card_pos_iff.mp
    have h' := hs.positive i
    unfold Atom.N at h'
    exact_mod_cast h'
  obtain ⟨m,ε,he,ht,⟨R'⟩⟩ :=
    M.N.batch M.reg (onBit σ P C B S) M.surv.1 M.strict.tendsto_atTop
  have hr := M.strict.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  refine M.site_per_port (m:=m) (ε:=ε) R' he ht ?_
  intro b
  exact address_fixed σ P C B ℓ hs M.N M.reg R' he ht hr M.represents b

end Scheme
end LinearTest.Hon.FiniteImage
