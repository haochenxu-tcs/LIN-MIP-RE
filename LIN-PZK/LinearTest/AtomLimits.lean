import LinearTest.AtomRoots

/-! # Rounding cyclic colors along a filter (P §2.3)

Both the number of atoms and their ranks may vary. A single sequence of
colors approximates the original marker on all the numbered points.
-/

noncomputable section
namespace LinearTest.Atom
open Filter
open scoped Topology Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ}

theorem phase_limit (p : ℕ) [NeZero p] {l : Filter ℕ}
    (V : ∀ i, U (r i)) (c : ∀ i, A i → ℂ)
    (hc : Tendsto (fun i => ‖(V i).val - diagA (r i) (c i)‖ /
      Real.sqrt (Fintype.card (Pt (r i)))) l (𝓝 0))
    (hp : Tendsto (fun i => HS.dist₂ (V i ^ p) 1) l (𝓝 0)) :
    ∃ f : ∀ i, A i → ZMod p,
      Tendsto (fun i => HS.dist₂ (V i) (phase (fun x : Pt (r i) => f i x.1))) l (𝓝 0) := by
  choose f hf using fun i => phase_round p (V i) (c i)
  have ht := (hc.const_mul (2 + 2 * (p : ℝ))).add hp
  rw [mul_zero,zero_add] at ht
  refine ⟨f,squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) ht⟩
  have h := div_le_div_of_nonneg_right (hf i)
    (Real.sqrt_nonneg (Fintype.card (Pt (r i)) : ℝ))
  rw [add_div,mul_div_assoc] at h
  exact h

end LinearTest.Atom
