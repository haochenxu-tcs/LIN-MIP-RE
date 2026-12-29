import LinearTest.MatrixCheeger
import LinearTest.CheegerDouble

/-!
# The constants for the doubled tuple in a corner (P Appendix L.1)

The identity of the matrix algebra here is the identity of the corner.
The normalized commutator sum for g pairs has denominator 8g.
-/

noncomputable section
namespace LinearTest.Cheeger
open Matrix Finset
open scoped Matrix BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n ι : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype ι] [Nonempty ι]

def norm₂ (x : Matrix n n ℂ) := ‖x‖ / Real.sqrt (Fintype.card n)

/-- The spectral gap of the symmetrized channel. -/
theorem channel_gap (V : ι → unitaryGroup n ℂ) {κ : ℝ} (hk : 0 < κ)
    (hc : ∀ q : Matrix n n ℂ, q.IsHermitian → q * q = q → 2 * q.rank ≤ Fintype.card n →
      κ / 8 * q.rank ≤ ((1 - q) * doubled V q).trace.re)
    (x : Matrix n n ℂ) :
    κ^2 / 128 * norm₂ (x - (x.trace / (Fintype.card n : ℂ)) • 1)^2 ≤
      energy (doubled V) x / Fintype.card n := by
  rw [show κ^2 / 128 = (κ / 8)^2 / 2 by ring]
  exact normalized (doubled_channel V) (by positivity) hc x

omit [Nonempty n] in
/-- The average commutator identity with the normalization of the doubled tuple. -/
theorem commutator_identity (V : ι → unitaryGroup n ℂ) (x : Matrix n n ℂ) :
    (𝔼 i, norm₂ ((V i).val * x - x * (V i).val)^2) / 4 =
      (energy (doubled V) x / Fintype.card n) / 2 := by
  simp only [norm₂, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← expect_div, doubled_energy]
  ring

/-- For g pairs, the bound on the normalized commutator sum.
The conclusion includes the rank-one corner. -/
theorem corner_gap {g : ℕ} [NeZero g] (V : Fin g × Bool → unitaryGroup n ℂ)
    {κ : ℝ} (hk : 0 < κ)
    (hc : ∀ q : Matrix n n ℂ, q.IsHermitian → q * q = q → 2 * q.rank ≤ Fintype.card n →
      κ / 8 * q.rank ≤ ((1 - q) * doubled V q).trace.re)
    (x : Matrix n n ℂ) :
    κ^2 / 256 * norm₂ (x - (x.trace / (Fintype.card n : ℂ)) • 1)^2 ≤
      (∑ j, norm₂ ((V j).val * x - x * (V j).val)^2) / (8 * g) := by
  have hi := commutator_identity V x
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, div_div,
    show (g : ℝ) * 2 * 4 = 8 * g by ring] at hi
  rw [hi]
  linarith only [channel_gap V hk hc x]

end LinearTest.Cheeger
