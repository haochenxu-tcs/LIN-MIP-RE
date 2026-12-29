import Recovery.AlgebraRank

/-! # Operator bounds for positive block weights -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I n m : Type} [Fintype I] [Fintype n] [DecidableEq n] [Fintype m]
  {b : ℕ}

def weightOp (E : I → Matrix n n ℂ) (x : I → ℝ) := ∑ i, x i • E i

theorem weight_herm (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i)) (x : I → ℝ) :
    (weightOp E x)ᴴ=weightOp E x := by
  rw [weightOp,conjTranspose_sum]
  exact sum_congr rfl fun i _ => by rw [conjTranspose_smul,star_trivial,(he i).herm]

theorem weight_square (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (x : I → ℝ) :
    (weightOp E x)ᴴ * weightOp E x = weightOp E (fun i => x i ^ 2) := by
  classical
  rw [weight_herm E he,weightOp,weightOp,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,sum_eq_single i]
  · rw [Matrix.smul_mul,Matrix.mul_smul,(he i).square,smul_smul,sq]
  · intro j _ h
    rw [Matrix.smul_mul,Matrix.mul_smul,ho i j (Ne.symm h),smul_zero,smul_zero]
  · exact fun h => False.elim (h (mem_univ _))

theorem weight_order (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    {x y : I → ℝ} (h : ∀ i, x i ≤ y i) :
    (weightOp E y - weightOp E x).PosSemidef := by
  rw [weightOp,weightOp,← sum_sub_distrib]
  suffices hs : ∀ S : Finset I, (∑ i ∈ S, (y i • E i - x i • E i)).PosSemidef from hs _
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact PosSemidef.zero
  | @insert i S hi ih =>
    rw [sum_insert hi,← sub_smul]
    exact (scale_pos (sub_nonneg.mpr (h i)) (he i).pos).add ih

theorem tilt_bounds (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1) (a : I → Fin (b+1)) :
    ((tilt E a)ᴴ * tilt E a - 1).PosSemidef ∧
      ((4:ℝ)^b • (1:Matrix n n ℂ) - (tilt E a)ᴴ * tilt E a).PosSemidef := by
  let x := fun i => (2:ℝ)^(a i).val
  have h1 (c : ℝ) : weightOp E (fun _ => c) = c • (1:Matrix n n ℂ) :=
    by rw [weightOp,← Finset.smul_sum,hu]
  have h2 : weightOp E (fun _ => 1) = 1 := by rw [h1,one_smul]
  have hs : (tilt E a)ᴴ * tilt E a = weightOp E (fun i => x i ^ 2) :=
    weight_square E he ho x
  rw [hs]
  constructor
  · rw [← h2]
    apply weight_order E he
    exact fun i => one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  · rw [← h1]
    apply weight_order E he
    intro i
    unfold x
    rw [← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (a i).isLt)

theorem tilt_norm (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    (a : I → Fin (b+1)) (X : Matrix n m ℂ) :
    ‖tilt E a * X‖^2 ≤ (4:ℝ)^b * ‖X‖^2 := by
  classical
  have h := tr_pos ((tilt_bounds E he ho hu a).2.conjTranspose_mul_mul_same X)
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] at h
  rw [HS.sq_trace,HS.sq_trace,conjTranspose_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact sub_nonneg.mp h

theorem tilt_commute (E : I → Matrix n n ℂ) (a : I → Fin (b+1))
    {v : Matrix n n ℂ} (hv : ∀ i, Commute v (E i)) : Commute v (tilt E a) := by
  show _ * _ = _ * _
  rw [tilt,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul,Matrix.smul_mul,(hv i).eq]

end LinearTest.Internal.Improvement
