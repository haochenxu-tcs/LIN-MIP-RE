import LinearTest.RegisterEndpoint
import LinearTest.InnerReadout

/-!
# Recovering a nonnegative integer witness from the joint tests

P §6, Appendices A–C, F and H. E and L are free natural numbers, and the
period M is common to every internal probe. There is no estimate involving
E times a measurement error. In particular the soundness thresholds are
independent of the machine label and period.
-/

noncomputable section
namespace LinearTest.Arithmetic
open GateFit InnerReadout

variable {M k L E : ℕ} [NeZero M] {ξ : ℝ}

def NestedChecks (A D : GateFit.Wire M) : Prop :=
  ∃ (B : Valuation.Reports M) (U : Inner M) (err : NestedGate.Pair M → ℝ),
    Carry.Rounding B A.b D.b A.a D.a ∧ Nonempty (Sharing U) ∧ Checks B U err

theorem ratio {α : Type} {C : List (Registers.Gate α)} {u : α} {P : α → GateFit.Wire M}
    (h : Tests ξ C u P) (i d : α) (hd : (P d).w ≠ 0) (hi : NestedChecks (P i) (P d)) :
    ∃ z : ℤ, (P i).w / (P d).w = z := by
  obtain ⟨B, U, err, hr, ⟨hshare⟩, hc⟩ := hi
  obtain ⟨V, X, hv⟩ := decoded_rows hshare hc (h.inRange i d hr)
  have hq : 0 ≤ Probe.q ξ := by
    unfold Probe.q Coefficient.delta Coefficient.mesh
    positivity
  exact ⟨_, Carry.integrality_of_reports (h.estimates i) (h.estimates d)
    hq h.hsmall hr hd hv⟩

/-- All original wires and all product auxiliaries refer to a fixed circuit. -/
abbrev Reg (H : PolyGate.Poly k) :=
  Registers.Wire (PolyGate.Wire H) (PolyGate.zeroGates H).length

abbrev Circuit (H : PolyGate.Poly k) := Registers.compile (PolyGate.zeroGates H)

variable [NeZero L] {H : PolyGate.Poly k}

/-- Input conditions on the common cyclic tables, with explicit tolerances
in the outer, inner, and external tests. -/
structure Joint (H : PolyGate.Poly k) (L E : ℕ) [NeZero L] (ξ : ℝ)
    (P : Reg H → GateFit.Wire M) : Prop where
  gates : Tests ξ (Circuit H) .unit P
  nested : ∀ j, NestedChecks (P (.old j)) (P .scale)
  external : Nonempty (ExternalFit.Tests L E ξ (P .scale).W.f (P (.old (PolyGate.code H))).W.f)

/-- Soundness starts at the measured probe comparisons. Rationality,
nonzero scale, the external scalar identity and integrality are conclusions
of previously verified results, with no assumptions about a representation. -/
theorem recover (hL : 1 < L) (hE : E < L) {P : Reg H → GateFit.Wire M}
    (h : Joint H L E ξ P) : ∃ y : Fin k → ℕ, PolyGate.eval H E 0 y = 0 := by
  obtain ⟨r,hr,hw⟩ := h.gates.solves
  obtain ⟨hext⟩ := h.external
  have hd : (P .scale).w ≠ 0 := by
    intro e
    have he : (r .scale : ℝ) = 0 := by rw [hw,e,mul_zero]
    exact (Registers.sound hr).1 (by exact_mod_cast he)
  have hcode := ExternalFit.soundness hL hE h.gates.hsmall (h.gates.fit .scale)
    (h.gates.fit (.old (PolyGate.code H))) hext
  exact PolyGate.of_frequencies (H := H) hr hw hcode
    (fun i => ratio h.gates (.old i) .scale hd (h.nested i))

end LinearTest.Arithmetic
