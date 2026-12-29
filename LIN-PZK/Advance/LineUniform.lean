import Advance.LineAverage
import Advance.LineMatch
import Advance.LineOrbit

/-! # Uniform intertwining for the whole operator unit ball, P p. 19

The bound below applies to actual rectangular blocks in an ambient
permutation. The same averaged block works for the whole group algebra.
The squared error is scaled by the size of the source component. -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 500000
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Group A] [Fintype A]

open ExpanderMass

variable {B : Type} [Group B] [Fintype B]

def pullFree (Q : Free B Y) (θ : A ≃* B) : Free A Y where
  act a := Q.act (θ a)
  one y := by rw [map_one,Q.one]
  mul a b y := by rw [map_mul,Q.mul]
  inj y := (Q.inj y).comp θ.injective

theorem pulled_shift (Q : Free B Y) (θ : A ≃* B) (c : A → ℂ) :
    shiftCombination (pullFree Q θ).act c = shiftCombination Q.act (c ∘ θ.symm) := by
  apply Fintype.sum_equiv θ.toEquiv
  intro a
  simp [pullFree]

theorem block_interchange {V W : Matrix Y X ℂ} {M : Matrix X X ℂ} {N : Matrix Y Y ℂ}
    (hm : OpBound M 1) (hn : OpBound N 1) (h : W*M = N*W) :
    ‖V*M-N*V‖ ≤ 2*‖W-V‖ := by
  rw [show V*M-N*V = N*(W-V)-(W-V)*M by
    rw [Matrix.mul_sub,Matrix.sub_mul,h]; abel,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (bound_columns hn _) (bound_rows hm _))

omit [Fintype Z] in
theorem uniform_matched [Nonempty X] (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z)
    (P : Free A X) (Q : Free B Y) (θ : A ≃* B) {δ : ℝ}
    (hp : ∀ a, metric e f U (P.perm a) (Q.perm (θ a)) ≤ δ) :
    ∃ W : Matrix Y X ℂ, ‖W - matchedBlock e f U‖^2 ≤ 2 * δ * Fintype.card X ∧
      (∀ c, W * shiftCombination P.act c = shiftCombination Q.act (c ∘ θ.symm) * W) ∧
      ∀ c, OpBound (shiftCombination P.act c) 1 →
        OpBound (shiftCombination Q.act (c ∘ θ.symm)) 1 ∧
        ‖matchedBlock e f U * shiftCombination P.act c -
         shiftCombination Q.act (c ∘ θ.symm) * matchedBlock e f U‖^2 ≤
          8 * δ * Fintype.card X := by
  let J := matchedBlock e f U
  let S := pullFree Q θ
  let W := averagedBlock P S J
  have hd : 0 ≤ δ := (density_nonneg _).trans (hp 1)
  have hh : ‖W-J‖^2 ≤ 2 * δ * Fintype.card X := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mp
    apply averaged_norm
    intro a
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    have hc := hp a
    rw [metric,density,div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card X)] at hc
    rw [mul_assoc]
    exact (matched_error e f U (P.perm a) (Q.perm (θ a))).trans
      (mul_le_mul_of_nonneg_left hc (by norm_num))
  have he (c) : W * shiftCombination P.act c = shiftCombination Q.act (c ∘ θ.symm) * W := by
    rw [← pulled_shift Q θ c]
    exact averaged_all P S J c
  refine ⟨W,hh,he,fun c hm => ?_⟩
  have hn : OpBound (shiftCombination Q.act (c ∘ θ.symm)) 1 := by
    rw [← pulled_shift Q θ c]; exact opBound_free P S hm
  refine ⟨hn,?_⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) (block_interchange (V:=J) hm hn (he c)) 2
  exact h.trans (by rw [mul_pow]; linarith only [hh])

end LinearTest.Path
