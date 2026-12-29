import Completeness
import Soundness
import Implementation
import PublicNames
import Resources
import Trim
import Resample
import Padding

/-!
## Simultaneous finite-game results

Theorem 10.2 is stated first for finite tables satisfying the width bound
on their whole row alphabet. The second statement only assumes the width
bound on positive-mass rows. It uses the proved support restriction.
-/
noncomputable section
namespace PZK
open LinearTest.Game Blocks
open scoped Classical BigOperators

def Output (G U : LCS) (z : Fin U.vars) (C : ℝ) : Prop :=
  (attained G → ∃ T : Strategy U, score T = 1 ∧ Exact T (rule U z)) ∧
  (1 - value G ≤ C * (1 - value U)) ∧
  Function.Surjective U.draw ∧ (∀ u, ∃ r i, U.port r i = u) ∧
  (∀ r, U.arity r = 1 ∨ U.arity r = 4) ∧
  U.rows ≤ 210 * supp G + 1 ∧ U.vars ≤ 230 * supp G + 1 ∧
  U.tape + 2 ≤ G.tape + 10 ∧
  (∀ r, ∃ pickPort : Sampling.Tape 2 → Fin (U.arity r),
    ∀ f : Fin (U.arity r) → ℝ, (𝔼 b, f (pickPort b)) = 𝔼 i, f i)

theorem output (G : LCS) (h : ArityFour G) :
    Output G (game G h) (pin G) (256 * Branches.C₀) :=
  ⟨lemma_10_5 G h, value_recovery G h (recover_strategy G h), game_surj G h,
   game_covered G h, game_arity G h, game_rows G h, game_vars G h, le_rfl,
   fun r => Sampling.incident _ (game_arity G h r)⟩

/-- The finite-game reduction, together with its sampler implementation.
The table of expressions is fixed before the source game is selected. -/
theorem finite_game :
    ∃ (C : ℝ) (T : Table), 1 ≤ C ∧ ∀ (G : LCS) (h : ArityFour G),
      Output G (game G h) (pin G) C ∧
      ∃ (S : LinearTest.Canon.Sampler) (d : SameDraw S.game (game G h) PUnit PUnit),
        Compiled T G h S ∧ Nonempty (PublicNames S (game G h) d) := by
  refine ⟨_,plans,recovery_constant,fun G h => ⟨output G h,?_⟩⟩
  obtain ⟨S,hs,⟨d⟩⟩ := implements G h
  exact ⟨S,d,hs,public_names _ _ _ (game_surj G h) (game_covered G h)⟩

/-- The numerical and strategy conclusions for every game of active arity ≤ 4. -/
theorem active_game :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : LCS), Trim.ActiveFour G →
      ∃ (U : LCS) (z : Fin U.vars), Output G U z C := by
  refine ⟨_,recovery_constant,fun G h => ?_⟩
  let H := Trim.game G
  have w := Trim.arity G h
  refine ⟨game H w, pin H, ?_⟩
  have he : supp H = supp G := Trim.support_card G
  have hv : value H = value G := Trim.value_eq G
  have hp : attained H ↔ attained G := Trim.perfect G
  have ht : H.tape = G.tape := rfl
  have result := output H w
  unfold Output at result
  rw [he,hv,hp,ht] at result
  exact result

/-- Combining the real strategy-level resampling lemma with the block game.
The two incidence bits are included in the displayed total of 11. -/
theorem resampled_game (G : LCS) (h : ArityFour G) :
    ∃ (U : LCS) (z : Fin U.vars),
      (attained G → ∃ T : Strategy U, score T = 1 ∧ Exact T (rule U z)) ∧
      1 - value G ≤ 2 * (256 * Branches.C₀) * (1 - value U) ∧
      U.rows ≤ 210 * supp G + 1 ∧ U.vars ≤ 230 * supp G + 1 ∧
      U.tape + 2 = Nat.clog 2 (supp G) + 11 := by
  let H := Resample.game G
  have w : ArityFour H := h
  obtain ⟨yes,loss,_,_,_,hr,hv,_⟩ := output H w
  have eq : supp H = supp G := Resample.support_card G
  rw [eq] at hr hv
  refine ⟨game H w, pin H, yes ∘ Resample.perfect G, ?_,hr,hv,rfl⟩
  rw [mul_assoc]
  exact (Resample.sound G).trans (mul_le_mul_of_nonneg_left loss (by norm_num))

end PZK
