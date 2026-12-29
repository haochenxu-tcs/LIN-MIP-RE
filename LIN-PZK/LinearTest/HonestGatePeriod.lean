import LinearTest.NestedPeriod

/-!
# A period for the outer physical frequencies of P B.2

Every multiple of the selected positive period clears all registers.
-/

namespace LinearTest.HonestGate

theorem period {α : Type} [Fintype α] (r : α → ℚ) :
    ∃ k : ℕ, 0 < k ∧ ∀ M : ℕ, k ∣ M → ∀ i, Valuation.Frequency M ((r i : ℝ) / 1024) := by
  let d : α → ℕ := fun i => (r i / 1024).den
  refine ⟨∏ i, d i, Finset.prod_pos (fun i _ => Rat.den_pos _), ?_⟩
  intro M hM i
  have h := NestedGate.frequency_of_den (q := r i / 1024)
    ((Finset.dvd_prod_of_mem d (Finset.mem_univ i)).trans hM)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

end LinearTest.HonestGate
