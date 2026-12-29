import Recovery.FrFamily
import Advance.PacketNodes
import Advance.PacketWalk
import Advance.TransBroken
/-! Concrete copy action and transport. Arbitrary address labels are
irrelevant to the relator budget. -/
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
noncomputable abbrev action (n : ℕ) (j : Packet.Sorts (M.D n).K) :
    Ground r → Perm ((M.D n).cnt j) := M.moves n j ∘ Sum.inl

noncomputable abbrev transport (n : ℕ) (j : Packet.Sorts (M.D n).K) :=
  M.N.connect (M.φ n) (Sum.inl : Ground r → Controls r)
    (M.action n j) (fun x => x.1.val.val) (M.basis n j)

abbrev Labels :=
  ∀ n j, (((concrete k p σ P C).pad B (M.φ n)).J ×
      Residue ((concrete k p σ P C).pad B (M.φ n)).m) →
        (M.D n).cnt j → Packet.Model (M.D n).K j

variable (L : M.Labels)
noncomputable def wire : M.Wiring := fun n =>
  ⟨M.action n,L n,(M.D n).initial.some.routes⟩

noncomputable abbrev chart (n : ℕ) := M.geo (M.wire L) n

theorem law_limit (hcol : ColorStationary σ P C B S) (w : Law (ground r))
    (he : Tower.Returns atTop (onControls σ P C B S) (Test.rename Sum.inl w.val)) :
    Tendsto (fun n => Framing.lawBudget (M.chart L n) (M.transport n) w) atTop (𝓝 0) := by
  have h₁ := Cut.trace_limit _ _ _ _ _ _ _ Sum.inl (M.edge hcol) w.val
  have h₂ := M.compare hcol (v := Test.rename Sum.inl w.val) (w := []) he
  have hl := h₁.add h₂
  rw [add_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hl
  · unfold Framing.lawBudget
    exact sum_nonneg fun j _ => mul_nonneg ((M.valid (M.wire L) n).nn j) (density_nonneg _)
  filter_upwards [M.strict.tendsto_atTop.eventually
    (M.N.broken_bound Sum.inl w.val he)] with n hn
  exact hn (M.hue n) M.level (M.deg n) (M.moves n) (M.basis n)

end Scheme
end LinearTest.Hon.FiniteImage
