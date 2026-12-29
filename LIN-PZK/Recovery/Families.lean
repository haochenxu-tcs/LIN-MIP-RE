import Recovery.FamilyDefs
import Recovery.Programs
import Recovery.HonOuter

/-! A fixed game family on all inputs. The finite lists of relators are
chosen before the machine, and each relator is checked against a concrete
integral group. There are no approximate-soundness hypotheses in the
attainment theorem. -/
noncomputable section
namespace LinearTest.Recovery
set_option synthInstance.maxSize 4096
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8
open scoped BigOperators Classical Matrix Topology
set_option maxHeartbeats 2200000

variable (W : Universal)

variable {p : ℕ} [Fact p.Prime] {U : Type} [Fintype U] [AddCommGroup U] [Module (ZMod p) U]
    (D : U →ₗ[ZMod p] Hon.Lift.TwoRing 8 p (Keys W))
    (R : Hon.Relators 8 (Keys W) (Hon.Panel.Coeff p U)) (C : Hon.Lift.Laws D)

theorem perfect (h2 : (2 : ZMod p) ≠ 0) (i : ℕ) (hi : halts i) :
    Game.attained (games W D R C i) := by
  let A := sys W D R C
  have hy := padded_yes A.time (Hon.Aux 8 (Keys W) (Hon.Panel.Coeff p U)) _ (W.yes i hi)
  have hF : (A.pad (book W) i).Fixed (univ.image Table8.move) :=
    sampler_steps W.H i A.time _
  obtain ⟨N,hN,haux⟩ := Hon.Lift.full_aux D (book W) layout (shapes W)
    (fun _ _ => rfl) R C scale i
  obtain ⟨M,hM,ha,hb,f,hf,hw⟩ :=
    yes_strategy (tests W D R C) i h2 hF (A.le_span scale) (A.mark _ _ i) hy N hN
  obtain ⟨aux,hv,hc⟩ := haux M ha hb f hf
  exact hw aux hv hc

/-- Both directions for the same game, with explicit residual obligations.
The theorem is usable for any of the displayed choices of D, R, C
for which one can verify the additional soundness conditions. -/
theorem conditional [Fintype (tests W D R C).K]
    (ht : RelativeT.Property Gamma ⊤) (h2 : (2 : ZMod p) ≠ 0)
    {E : Internal.Equations (tests W D R C).K}
    (he : covered (tests W D R C) E)
    (hg : RelativeT.Property (Internal.Presented E) ⊤)
    (ha : Approximate (tests W D R C) p)
    (hl : Local (tests W D R C) layout p) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (∀ i, Game.ArityFour (games W D R C i)) ∧
      (∀ i, halts i → Game.attained (games W D R C i)) ∧
      (∀ i, ¬ halts i → Game.value (games W D R C i) ≤ s) ∧
      Compiles (games W D R C) s := by
  let A := sys W D R C
  obtain ⟨s,h0,h1,hn⟩ := soundness W (fun _ => A.time)
    (Hon.Aux 8 (Keys W) (Hon.Panel.Coeff p U)) (tests W D R C) ht h2
    (A.le_span scale) he hg ha hl
  exact ⟨s,h0,h1,four W D R C,perfect W D R C h2,hn,
    preprocess _ s (four W D R C) (perfect W D R C h2) hn⟩

end LinearTest.Recovery
