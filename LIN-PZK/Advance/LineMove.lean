import Advance.LineHamming
import Advance.AcrossAmbient

/-! # Extending old permutations by the identity preserves the tested laws -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Filter Atom Correction
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

open scoped BigOperators
namespace Halo
variable {Z F : Type} [Fintype Z] [Nonempty Z] [Group F] [Fintype F]
    (B : Type) [Fintype B] (V : F → Perm Z)

theorem move_defect (a : F) :
    permutationDefect (fun g => move B (V g)) a ≤ permutationDefect V a := by
  refine expect_le_expect fun k _ => ?_
  have h := move_cost B (V (a*k)) (V a*V k)
  change Hamming.d _ (moveHom B (V a * V k)) ≤ _ at h
  rw [map_mul] at h
  exact h

theorem move_defect_nn (a : F) :
    0 ≤ permutationDefect (fun g => move B (V g)) a :=
  expect_nonneg fun _ _ => Hamming.invariant.nonneg _ _

end Halo

variable {Z F : ℕ → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    [∀ i, Group (F i)] [∀ i, Fintype (F i)]

abbrev enlargedQuery (B : ℕ → Type) [∀ i, Fintype (B i)] [∀ i, DecidableEq (Z i ⊕ B i)]
    (V : ∀ i, F i → Perm (Z i)) (i : ℕ) (g : F i) :=
  pointUnitary (Halo.move (B i) (V i g))

variable (B : ℕ → Type) [∀ i, Fintype (B i)] [∀ i, DecidableEq (Z i ⊕ B i)]
    (V : ∀ i, F i → Perm (Z i))

theorem enlarged_etaAt (a : ∀ i, F i)
    (h : Tendsto (fun i => permutationDefect (V i) (a i)) atTop (𝓝 0)) :
    Tendsto (fun i => etaAt (enlargedQuery B V i) (a i)) atTop (𝓝 0) := by
  have ht := h.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero ?_ ?_ ht
  · intro i
    rw [point_etaAt (fun g => Halo.move (B i) (V i g))]
    exact mul_nonneg (by norm_num) (Halo.move_defect_nn _ _ _)
  · intro i
    rw [point_etaAt (fun g => Halo.move (B i) (V i g))]
    exact mul_le_mul_of_nonneg_left (Halo.move_defect _ _ _) (by norm_num)

theorem enlarged_eta
    (h : Tendsto (fun i => 𝔼 a, permutationDefect (V i) a) atTop (𝓝 0)) :
    Tendsto (fun i => eta (enlargedQuery B V i)) atTop (𝓝 0) := by
  have ht := h.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero ?_ ?_ ht
  · intro i
    rw [point_eta (fun g => Halo.move (B i) (V i g))]
    exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => Halo.move_defect_nn _ _ _)
  · intro i
    rw [point_eta (fun g => Halo.move (B i) (V i g))]
    exact mul_le_mul_of_nonneg_left (expect_le_expect fun _ _ => Halo.move_defect _ _ _)
      (by norm_num)

theorem enlarged_etaLaw {ν : ∀ i, F i → ℝ} (hν : ∀ i g, 0 ≤ ν i g)
    (h : Tendsto (fun i => ∑ a, ν i a * permutationDefect (V i) a) atTop (𝓝 0)) :
    Tendsto (fun i => etaLaw (enlargedQuery B V i) (ν i)) atTop (𝓝 0) := by
  have ht := h.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero ?_ ?_ ht
  · intro i
    rw [point_etaLaw (fun g => Halo.move (B i) (V i g))]
    exact mul_nonneg (by norm_num) (sum_nonneg fun g _ =>
      mul_nonneg (hν i g) (Halo.move_defect_nn _ _ _))
  · intro i
    rw [point_etaLaw (fun g => Halo.move (B i) (V i g))]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (Halo.move_defect _ _ _) (hν i g)) (by norm_num)

theorem enlarged_distance (Y W : ∀ i, Perm (Z i))
    (h : Tendsto (fun i => Hamming.d (Y i) (W i)) atTop (𝓝 0)) :
    Tendsto (fun i => HS.dist₂ (pointUnitary (Halo.move (B i) (Y i)))
      (pointUnitary (Halo.move (B i) (W i)))) atTop (𝓝 0) := by
  have ht := (h.const_mul 2).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht
  refine squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) ht
  apply Real.le_sqrt_of_sq_le
  rw [pointUnitary_squared]
  exact mul_le_mul_of_nonneg_left (Halo.move_cost _ _ _) (by norm_num)

end LinearTest.Path
