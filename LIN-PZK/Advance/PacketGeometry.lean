import Advance.PacketCuts
import Advance.PacketProfile
import Advance.PathDirectLimit
import Advance.ControlFixed
import Advance.ControlReturns
/-! From a single set of labels approximating the untransported queries
to all six geometric estimates. The finite law list is installed
before the choice of any point assignment or period. -/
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
variable (L : M.Labels)

variable [Fintype O] (V : O → Shape r)
open Draw.Plan

noncomputable abbrev finished (n : ℕ) :=
  Framing.extend (M.chart L n) (M.transport n)

theorem fits {ℓ : ℕ}
    {R : Presentation.MatrixData ((concrete k p σ P C).pad B) p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R atTop S d)
    (hi : Center.groundList V ⊆ P.chart)
    {F : Finset (Fin r → ℤ)} (hF : ∀ n, (M.plan n).Fixed F)
    (hcol : ColorStationary σ P C B S) (hc : M.TracksColors)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hgap : ∀ i, Framing.Tower.GapBound (S i) V (b i))
    (hsite : Tendsto (M.siteMean L) atTop (𝓝 0)) :
    FiniteDirectFits M.plan V (fun i => S (M.φ i)) (M.finished L)
      (min (distance r p J η) 1) 2304 atTop := by
  refine Framing.finite_direct_fits_fixed (M.chart L) M.transport V
    (M.valid (M.wire L)) hF (M.repair_limit (M.wire L)) (M.query_limit L hcol hF hsite)
    (M.profile_limit L hcol hc) (M.cuts_limit L V hcol hb hgap hsite) ?_
  intro w hw
  exact M.law_limit L hcol w (ground_returns_full σ P C B ℓ hs V hi w hw)

end Scheme
end LinearTest.Hon.FiniteImage
