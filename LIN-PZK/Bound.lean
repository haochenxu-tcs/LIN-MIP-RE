import BlockGame
import Branches

/-!
# Passing from recovery of each strategy to entangled values, (199)

Taking a supremum in the transformed game does not require attainment.
-/
noncomputable section
namespace PZK.Blocks
open LinearTest.Game PZK.Branches

theorem recovery_constant : 1 ≤ 256 * C₀ := by
  norm_num [C₀]

theorem value_recovery (G : LCS) (h : ArityFour G)
    (recovers : ∀ T : Strategy (game G h), ∃ S : Strategy G,
      1 - score S ≤ 256 * C₀ * (1 - score T)) :
    1 - value G ≤ 256 * C₀ * (1 - value (game G h)) := by
  have hc : 0 < 256 * C₀ := zero_lt_one.trans_le recovery_constant
  rw [← div_le_iff₀' hc, le_sub_comm]
  refine value_le.mpr fun T => ?_
  rw [le_sub_comm, div_le_iff₀' hc]
  obtain ⟨S, hS⟩ := recovers T
  exact (sub_le_sub_left (value_le.mp (le_refl (value G)) S) 1).trans hS

theorem of_recovery
    (recovers : ∀ G (h : ArityFour G) (T : Strategy (game G h)), ∃ S : Strategy G,
      1 - score S ≤ 256 * C₀ * (1 - score T)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ G (h : ArityFour G), 1 - value G ≤ C * (1 - value (game G h)) :=
  ⟨256 * C₀, recovery_constant, fun G h => value_recovery G h (recovers G h)⟩

end PZK.Blocks
