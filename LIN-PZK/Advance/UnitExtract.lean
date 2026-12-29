import Advance.PacketMain
import Advance.UnitCertificates

/-! Same-table extraction on the concrete family. The readout and the
subsequence of common-period tables are kept in the statement. No claim
is made that the subsequence can be effectively chosen. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8
open Hon.Generate Hon.FiniteImage Internal
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000
set_option Elab.async false

variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

def CertifiedExtraction (η : ℝ) : Prop :=
  ∀ (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (family W p R C Z (e i))),
    Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0) →
    ∃ (ψ : ℕ → ℕ) (M : MatrixData (experiments W p R C Z ∘ (e ∘ ψ)) p)
      (S : ∀ n, (experiments W p R C Z (e (ψ n))).Points p) (d : ℕ → ℝ) (φ : ℕ → ℕ),
      StrictMono ψ ∧ StrictMono φ ∧
      ((checks W p R C Z).along (e ∘ ψ)).small M ∧
      ((checks W p R C Z).along (e ∘ ψ)).Readout M atTop S d ∧
      Observed W p R C Z η (e ∘ ψ) S d ∧
      CertifiedTables W (fun _ => (sampling W p R C Z).time)
        (Hon.Aux 8 (Keys W) (Labels W p)) ((e ∘ ψ) ∘ φ) atTop

theorem certified_extraction {δ η : ℝ}
    (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤)
    (hi : Center.groundList layout ⊆ R.chart) :
    CertifiedExtraction W p R C Z η := by
  intro e B hl
  obtain ⟨ψ,A,S,d,hψ,hA,hs,ho⟩ := extract_players W p R C Z hp hc hz e B hl
  obtain ⟨φ,hφ,ht⟩ := readout_common W p R C Z (odd_of_threshold p hp) hi _ A S d hs ho
  exact ⟨ψ,A,S,d,φ,hψ,hφ,hA,hs,ho,certify_common W _ _ _ ht⟩

theorem parity_integer_extraction :
    let W := univPoly
    ∃ (s : ℝ), 0 < s ∧ s < 1 ∧ ∃ (p : ℕ) (_hp : Fact p.Prime)
      (R : Lists W p) (C : OuterLists W p) (Z : Relations W p) (η : ℝ),
      ReductionAt W p R C Z s ∧ CertifiedExtraction W p R C Z η := by
  intro W
  obtain ⟨δ,η,p,hp,_,hs,Z,hz,h⟩ := machine_sound 0
  letI : Fact p.Prime := hp
  let R : Lists W p := ⟨∅,∅⟩
  obtain ⟨hf,⟨s,h₀,h₁,hn,hc,hw⟩,hd⟩ := h R
  exact ⟨s,h₀,h₁,p,hp,Center.addGround layout R,fixedC 8 p (Keys W),Z,η,
    ⟨hf.arity,hf.yes,hn,hc,hf.timed,hd,hw⟩,
    certified_extraction W _ _ _ _ hs (fixedC_phi _ _ _) hz (Center.hasGround layout R)⟩

end LinearTest.Recovery
