import Advance.LineBuild

/-! # Dimension loss of the coherent cores -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}

variable {E : I → Matrix n n ℂ} {t : Finset I} {r : I → I → Prop}
  {o : I → I} {U W : I → Matrix n n ℂ}


theorem line_loss_coeff (hr : 0 ≤ ρ) (hs : ρ ≤ 1) :
    8*ρ^2+2*ρ ≤ Real.sqrt (100000*ρ) := by
  have h1 : 8*ρ^2+2*ρ ≤ 10*ρ := by
    linarith only [mul_le_mul_of_nonneg_left hs hr]
  refine h1.trans (Real.le_sqrt_of_sq_le ?_)
  linarith only [hr,mul_le_mul_of_nonneg_left hs hr]

theorem Anchored.block_loss (h : Anchored E t F ρ r o U)
    (hE : ∀ i, Projection (E i)) (hu : ∑ i, E i=1)
    (hret : ∀ i j, r i j → i ∈ t ∧ j ∈ t)
    (hre : ∀ i ∈ t, r i i)
    (ht : (1-∑ i ∈ t, E i).trace.re ≤ 8*ρ^2*Fintype.card n)
    (hr : 0 ≤ ρ) (hs : ρ ≤ 1) :
    (1-∑ i, unitBlock r U i i).trace.re ≤ Real.sqrt (100000*ρ) * Fintype.card n := by
  have hT : (∑ i ∈ t, unitBlock r U i i) = ∑ i, unitBlock r U i i := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    exact block_zero (fun hj => hi (hret i i hj).1) U
  have he : (∑ i ∈ t, (E i).trace.re) ≤ Fintype.card n := by
    calc
      _ ≤ ∑ i, (E i).trace.re :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hE i).tr_nonneg
      _ = _ := by
        rw [← Complex.re_sum,← trace_sum,hu,trace_one,Complex.natCast_re]
  have h1 : (1-2*ρ)*(∑ i ∈ t, (E i).trace.re) ≤
      ∑ i ∈ t, (unitBlock r U i i).trace.re := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    rw [block_eq (hre i hi),trace_mul_comm,h.initial _ hi]
    exact h.large _ hi
  rw [trace_sub,Complex.sub_re,trace_sum,Complex.re_sum] at ht
  rw [← hT,trace_sub,Complex.sub_re,trace_sum,Complex.re_sum]
  linarith only [h1,ht,mul_le_mul_of_nonneg_left he hr,
    mul_le_mul_of_nonneg_right (line_loss_coeff hr hs) (Nat.cast_nonneg (α:=ℝ) (Fintype.card n))]

end LinearTest.Internal.Improvement
