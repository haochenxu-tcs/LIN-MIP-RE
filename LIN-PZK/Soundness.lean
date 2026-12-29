import Bound
import Recovered

/-!
# Soundness of the five-share transformation

The state and both measurement families are constructed for each supplied
finite-dimensional strategy. The passage to the entangled value uses the
supremum over all finite dimensions, so it needs no optimizing strategy.
-/
noncomputable section
namespace PZK.Blocks
open LinearTest.Game PZK.Branches

/-- From an arbitrary mixed-state, POVM strategy on the new game, construct
a strategy on the original game with loss at most a fixed multiple. -/
theorem recover_strategy (G : LCS) (h : ArityFour G) (T : Strategy (game G h)) :
    ∃ S : Strategy G, 1 - score S ≤ 256 * C₀ * (1 - score T) := by
  obtain ⟨m, fm, dm, M, hM⟩ := Projective.extract T
  obtain ⟨S, hS⟩ := Sequential.recovered G h M
  exact ⟨S, hS.trans (mul_le_mul_of_nonneg_left hM (zero_le_one.trans recovery_constant))⟩

/-- Theorem 10.2(ii), Equation (199). -/
theorem loss_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ G (h : ArityFour G),
      1 - value G ≤ C * (1 - value (game G h)) :=
  of_recovery recover_strategy

end PZK.Blocks
