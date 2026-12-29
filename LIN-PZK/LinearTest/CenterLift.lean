import LinearTest.CenterAverage

/-!
# Lifting central sequences to finite matrix centers (P L.2)

Commutation is tested against arbitrary sequences of coordinate unitaries.
The only additional hypothesis for a lift to the center is approximation
by matrices in the given star-closed coordinate algebras.
-/
noncomputable section
namespace LinearTest.Center
open Matrix Filter
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

private theorem commutator_estimate {X : Type} [Fintype X] [DecidableEq X]
    (V A : Matrix X X ℂ) (U : unitaryGroup X ℂ) :
    ‖U.val * A - A * U.val‖ ≤ ‖U.val * V - V * U.val‖ + 2 * ‖V - A‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (U.val * A) (U.val * V) (A * U.val)
  have g := norm_sub_le_norm_sub_add_norm_sub (U.val * V) (V * U.val) (A * U.val)
  rw [← Matrix.mul_sub,HS.left,norm_sub_rev A V] at h
  rw [← Matrix.sub_mul,HS.right] at g
  linarith only [h,g]

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {l : Filter ℕ}
    (C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ))
    (hstar : ∀ i, ∀ B ∈ C i, Bᴴ ∈ C i) (V : ∀ i, Matrix (X i) (X i) ℂ)
include hstar

/-- Lifting to the ambient commutant, with no need for proximity to C. -/
theorem commutant_lift_bound
    (hU : ∀ U : ∀ i, unitaryGroup (X i) ℂ, (∀ i, (U i).val ∈ C i) →
      Tendsto (fun i => ‖(U i).val * V i - V i * (U i).val‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)) :
    ∃ W : ∀ i, Matrix (X i) (X i) ℂ, (∀ i, ∀ B ∈ C i, Commute (W i) B) ∧
      (∀ i, V i ∈ C i → W i ∈ C i) ∧
      (∀ i R, OpBound (V i) R → OpBound (W i) R) ∧
      Tendsto (fun i => ‖V i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0) := by
  choose W hw hc hb U hu he using fun i => average_bound (C i) (hstar i) (V i)
  refine ⟨W,hw,hc,hb,squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_
    (show Tendsto (fun i => 2 * (‖(U i).val * V i - V i * (U i).val‖ /
      Real.sqrt (Fintype.card (X i) : ℝ))) l (𝓝 0) by
        simpa only [mul_zero] using (hU U hu).const_mul 2)⟩
  intro i
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (he i) (Real.sqrt_nonneg _)

/-- Lifting to the ambient commutant, with no need for proximity to C. -/
theorem commutant_lift
    (hU : ∀ U : ∀ i, unitaryGroup (X i) ℂ, (∀ i, (U i).val ∈ C i) →
      Tendsto (fun i => ‖(U i).val * V i - V i * (U i).val‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)) :
    ∃ W : ∀ i, Matrix (X i) (X i) ℂ, (∀ i, ∀ B ∈ C i, Commute (W i) B) ∧
      (∀ i, V i ∈ C i → W i ∈ C i) ∧
      Tendsto (fun i => ‖V i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0) := by
  obtain ⟨W,hw,hm,_,ht⟩ := commutant_lift_bound C hstar V hU
  exact ⟨W,hw,hm,ht⟩

/-- The center of a represented algebra is represented by the coordinate
centers in normalized Hilbert–Schmidt distance. -/
theorem center_lift_from
    (A : ∀ i, Matrix (X i) (X i) ℂ) (ha : ∀ i, A i ∈ C i)
    (ht : Tendsto (fun i => ‖V i - A i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0))
    (hU : ∀ U : ∀ i, unitaryGroup (X i) ℂ, (∀ i, (U i).val ∈ C i) →
      Tendsto (fun i => ‖(U i).val * V i - V i * (U i).val‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)) :
    ∃ W : ∀ i, Matrix (X i) (X i) ℂ, (∀ i, W i ∈ center (C i)) ∧
      (∀ i R, OpBound (A i) R → OpBound (W i) R) ∧
      Tendsto (fun i => ‖V i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0) := by
  have hc (U : ∀ i, unitaryGroup (X i) ℂ) (hu : ∀ i, (U i).val ∈ C i) :
      Tendsto (fun i => ‖(U i).val * A i - A i * (U i).val‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0) := by
    have hb := (hU U hu).add (ht.const_mul 2)
    rw [mul_zero,zero_add] at hb
    refine squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ hb
    intro i
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (commutator_estimate _ _ _) (Real.sqrt_nonneg _)
  obtain ⟨W,hw,hm,ho,he⟩ := commutant_lift_bound C hstar A hc
  have hb := ht.add he
  rw [zero_add] at hb
  refine ⟨W,fun i => mem_center.mpr ⟨hm i (ha i),hw i⟩,ho,
    squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ hb⟩
  intro i
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.sqrt_nonneg _)


/-- The center of a represented algebra is represented by the coordinate
centers in normalized Hilbert–Schmidt distance. -/
theorem center_lift
    (hC : ∃ W : ∀ i, Matrix (X i) (X i) ℂ, (∀ i, W i ∈ C i) ∧
      Tendsto (fun i => ‖V i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0))
    (hU : ∀ U : ∀ i, unitaryGroup (X i) ℂ, (∀ i, (U i).val ∈ C i) →
      Tendsto (fun i => ‖(U i).val * V i - V i * (U i).val‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)) :
    ∃ W : ∀ i, Matrix (X i) (X i) ℂ, (∀ i, W i ∈ center (C i)) ∧
      Tendsto (fun i => ‖V i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0) := by
  obtain ⟨A,ha,ht⟩ := hC
  obtain ⟨W,hw,_,he⟩ := center_lift_from C hstar V A ha ht hU
  exact ⟨W,hw,he⟩

/-- The center of a represented algebra is represented by the coordinate
centers in normalized Hilbert–Schmidt distance. -/
theorem center_lift_bound (R : ℝ)
    (hC : ∃ W : ∀ i, Matrix (X i) (X i) ℂ, (∀ i, W i ∈ C i) ∧ (∀ i, OpBound (W i) R) ∧
      Tendsto (fun i => ‖V i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0))
    (hU : ∀ U : ∀ i, unitaryGroup (X i) ℂ, (∀ i, (U i).val ∈ C i) →
      Tendsto (fun i => ‖(U i).val * V i - V i * (U i).val‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)) :
    ∃ W : ∀ i, Matrix (X i) (X i) ℂ, (∀ i, W i ∈ center (C i)) ∧
      (∀ i, OpBound (W i) R) ∧
      Tendsto (fun i => ‖V i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0) := by
  obtain ⟨A,ha,ho,ht⟩ := hC
  obtain ⟨W,hw,hm,he⟩ := center_lift_from C hstar V A ha ht hU
  exact ⟨W,hw,fun i => hm i R (ho i),he⟩

end LinearTest.Center
