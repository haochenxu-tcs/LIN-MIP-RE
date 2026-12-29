import DummyHaltCore
import DummyGeometry

/-!
# Arithmetic soundness along the readout

The common subsequence supplies finite charts and arbitrarily accurate
tables for the corresponding input instances. In particular a sequence
of nonhalting instances cannot have these readouts.
-/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Generate Draw Filter Table8
open scoped Classical Topology
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span

variable {p : ℕ} [Fact p.Prime] (w : ℕ → Instance)
    (R : Hon.Relators 8 J (H 8 p J)) (C : Hon.Lift.Laws (directionMap 8 p J))
    {ℓ : ℕ} {δ η : ℝ}
    {Q : Plan.Presentation.MatrixData ((concrete 0 p shapes R C).pad (book w)) p}
    {S : ∀ i, ((concrete 0 p shapes R C).pad (book w) i).Points p}
    {d : ℕ → ℝ}

theorem of_readout
    (hs : ((concrete 0 p shapes R C).presentation (book w) ℓ).Readout Q atTop S d)
    (h₂ : (2 : ZMod p) ≠ 0) (hi : Center.groundList layout ⊆ R.chart)
    (hphi : phiC 8 p J ⊆ C) (hp : Repair.Flags.Sufficient (exponent 8 J) p δ η)
    (hcol : Scheme.ColorStationaryInternal shapes R C (book w) S)
    (he : Tendsto (fun i => (pts (w i) (concrete 0 p shapes R C) (S i)).loss (coins (w i)))
      atTop (𝓝 0)) : ∃ i, Halt (w i).E := by
  obtain ⟨M,hc,L,e,ht,hfee⟩ := labeled_scheme w R C hs hphi hp hcol
  have h := fits w R C M L hs hi hcol hc ht hfee
  obtain ⟨n,hn⟩ := (halt_along w R C M h₂ he _ h).exists
  exact ⟨M.φ n,hn⟩

end PZK.Input.Index.Dummy
