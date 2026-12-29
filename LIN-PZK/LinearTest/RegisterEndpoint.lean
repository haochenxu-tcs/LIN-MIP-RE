import LinearTest.PolyGate

/-!
# Bounded registers at endpoint zero

Combines the polynomial circuit of P A.1 and E 2.1 with the rational register
rescaling of P A.2 and E 2.2. The forward direction allows any prescribed
nonnegative integer multiplier L in the small-frequency bound of P §6.
The reverse direction only requires the gate equations, the code equality,
and integrality of the decoded old registers. No bound on the decoded solution
or sign assumption on its scale is required.
-/
namespace LinearTest.PolyGate
open Registers

/-- Recover a natural polynomial witness from a rational register solution. -/
theorem of_registers {k E : ℕ} {H : Poly k}
    {r : Registers.Wire (Wire H) (zeroGates H).length → ℚ}
    (h : Registers.Solves (Registers.compile (zeroGates H)) r)
    (hy : r (.old (code H)) = (E : ℚ) * r .scale)
    (hint : ∀ j, ∃ z : ℤ, r (.old j) / r .scale = (z : ℚ)) :
    ∃ y, eval H E 0 y = 0 := by
  obtain ⟨hd, hs⟩ := Registers.sound h
  refine (zeroGates_iff H E).mpr ⟨decode r, hs, ?_, hint⟩
  rw [decode, hy, mul_div_cancel_right₀ _ hd]

/-- Arbitrarily small positive scale, all registers bounded by two, and precise
integrality after division by the common scale. -/
theorem bounded_iff {k : ℕ} (H : Poly k) (E L : ℕ) :
    (∃ y, eval H E 0 y = 0) ↔
    ∃ r : Registers.Wire (Wire H) (zeroGates H).length → ℚ,
      Registers.Solves (Registers.compile (zeroGates H)) r ∧
      (∀ j, |r j| ≤ 2) ∧ 0 < r .scale ∧ r .unit = 1 ∧
      (L : ℝ) * ((r .scale : ℝ) / 1024) < 1/500 ∧
      r (.old (code H)) = (E : ℚ) * r .scale ∧
      ∀ i, ∃ z : ℤ, r (.old i) / r .scale = (z : ℚ) := by
  constructor
  · intro h
    obtain ⟨x, hx, hc, hi⟩ := (zeroGates_iff H E).mp h
    have hL : 0 < (L : ℝ) + 1 := by positivity
    obtain ⟨r, hr, hu, hp, hs, ho, _, _, hb⟩ :=
      Registers.bounded_lift hx (one_div_pos.mpr hL)
    refine ⟨r, hr, hb, hp, hu, ?_, ?_, ?_⟩
    · have hpos : 0 < (r .scale : ℝ) := by exact_mod_cast hp
      have ht := (lt_div_iff₀ hL).mp hs
      nlinarith
    · rw [ho, hc, mul_comm]
    · intro i
      rw [ho, mul_div_cancel_left₀ _ hp.ne']
      exact hi i
  · rintro ⟨r, h, _, _, _, _, hc, hi⟩
    exact of_registers h hc hi

/-- The register values are rational and the frequencies are real. Multiplication
by 1024 cancels from each ratio, including the code ratio. -/
theorem of_frequencies {k E : ℕ} {H : Poly k}
    {r : Registers.Wire (Wire H) (zeroGates H).length → ℚ}
    (h : Registers.Solves (Registers.compile (zeroGates H)) r)
    {w : Registers.Wire (Wire H) (zeroGates H).length → ℝ}
    (hw : ∀ j, (r j : ℝ) = 1024 * w j)
    (hy : w (.old (code H)) = (E : ℝ) * w .scale)
    (hint : ∀ j, ∃ z : ℤ, w (.old j) / w .scale = z) :
    ∃ y, eval H E 0 y = 0 := by
  apply of_registers h
  · have he : (r (.old (code H)) : ℝ) = (E : ℝ) * (r .scale : ℝ) := by
      rw [hw, hy, hw]
      ring
    exact_mod_cast he
  · intro j
    obtain ⟨z, hz⟩ := hint j
    refine ⟨z, ?_⟩
    have he : (r (.old j) : ℝ) / (r .scale : ℝ) = (z : ℝ) := by
      rw [hw, hw, mul_div_mul_left _ _ (by norm_num : (1024 : ℝ) ≠ 0), hz]
    exact_mod_cast he

end LinearTest.PolyGate
