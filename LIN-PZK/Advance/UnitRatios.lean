import LinearTest.ArithmeticSequence

/-! Direct recovery of all integer wire values from the very frequencies
fitted to the measured tables. This calculation is independent of the choice
of polynomial, its interpretation, or any halting predicate. -/
noncomputable section
namespace LinearTest.Arithmetic.Decoder
open PolyGate
set_option maxHeartbeats 195000

variable {M L E k : ℕ} [NeZero M] [NeZero L] {H : Poly k}
    {P : Reg H → GateFit.Wire M}

def quotient (P : Reg H → GateFit.Wire M) (j : Wire H) : ℝ :=
  (P (.old j)).w / (P .scale).w

/-- Defined on all tables. The theorem below ensures that the floor
does nothing on a table with small measured loss. -/
def wires (P : Reg H → GateFit.Wire M) (j : Wire H) : ℤ :=
  ⌊quotient P j⌋

theorem measurements
    (h : Measurements H 1 L E (1 / 10^22) P) (hL : 1 < L) (hE : E < L) :
    (P .scale).w ≠ 0 ∧
    (∀ j, quotient P j = (wires P j : ℝ)) ∧
    Registers.Solves (zeroGates H) (fun j => (wires P j : ℚ)) ∧
    wires P (code H) = E ∧
    ∃ r : Reg H → ℚ, Registers.Solves (Circuit H) r ∧
      (∀ j, (r j : ℝ) = 1024 * (P j).w) ∧
      ∀ j, Registers.decode r j = (wires P j : ℚ) := by
  have hj : Joint H L E (1/10^22) P :=
    ⟨⟨h.nonneg,ExternalFit.q_small (by norm_num),h.wire,h.unit,h.gate⟩,
      fun j => (h.inner j).measured (by norm_num),h.external⟩
  obtain ⟨r,hr,hw⟩ := hj.gates.solves
  have hdec := Registers.sound hr
  have hd : (P .scale).w ≠ 0 := by
    intro h0
    have he : (r .scale : ℝ) = 0 := by rw [hw,h0,mul_zero]
    exact hdec.1 (by exact_mod_cast he)
  have hi (j : Wire H) : quotient P j = (wires P j : ℝ) := by
    obtain ⟨z,hz⟩ := ratio hj.gates (.old j) .scale hd (hj.nested j)
    rw [wires,quotient,hz,Int.floor_intCast]
  have he (j : Wire H) : Registers.decode r j = (wires P j : ℚ) := by
    have he' : (r (.old j) : ℝ) / (r .scale : ℝ) = (wires P j : ℝ) := by
      rw [hw,hw,mul_div_mul_left _ _ (by norm_num : (1024 : ℝ) ≠ 0)]
      exact hi j
    unfold Registers.decode
    exact_mod_cast he'
  refine ⟨hd,hi,?_,?_,r,hr,hw,he⟩
  · rw [← funext he]
    exact hdec.2
  · obtain ⟨hx⟩ := hj.external
    have hc := ExternalFit.soundness hL hE hj.gates.hsmall (hj.gates.fit .scale)
      (hj.gates.fit (.old (code H))) hx
    have hce : (wires P (code H) : ℝ) = E := by
      rw [← hi,quotient,hc,mul_div_cancel_right₀ _ hd]
    exact_mod_cast hce

end LinearTest.Arithmetic.Decoder
