import Advance.RankDiagonal

/-! Replacing all diagonal corners by normalized traces.
The error estimate is independent of the number and sizes of blocks. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Center
variable {I : Type} [Fintype I] {E : I → Matrix n n ℂ}
  {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {σ : ℝ}

def rankDiag (E : I → Matrix n n ℂ) (A : Matrix n n ℂ) :=
  ∑ i, E i * A * E i

def rankScalar (E : I → Matrix n n ℂ) (A : Matrix n n ℂ) :=
  ∑ i, ((E i * A * E i).trace / (E i).trace) • E i

/-- An exactly prescribed diagonal, with all other corners left to H. -/
def rankOff (E : I → Matrix n n ℂ) (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (A : Matrix n n ℂ) := H (A-rankDiag E A) + rankScalar E A

structure Corners (E : I → Matrix n n ℂ) (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (σ : ℝ) : Prop where
  proj : ∀ i, Projection (E i)
  live : ∀ i, E i ≠ 0
  disjoint : ∀ i j, i ≠ j → E i * E j = 0
  total : ∑ i, E i=1
  bimod : ∀ i j A, H (E i * A * E j)=E i * H A * E j
  scalar : ∀ i A, E i * A = A → A * E i = A →
    ‖H A - (A.trace / (E i).trace) • E i‖ ≤ σ * ‖A‖

theorem Corners.error (h : Corners E H σ) (A : Matrix n n ℂ) (i : I) :
    E i * (H A - rankOff E H A) =
      H (E i*A*E i) - ((E i*A*E i).trace / (E i).trace) • E i := by
  classical
  have h1 : E i * H (rankDiag E A) = H (E i*A*E i) := by
    rw [rankDiag,map_sum,Matrix.mul_sum,sum_eq_single i]
    · rw [h.bimod,← Matrix.mul_assoc,← Matrix.mul_assoc,(h.proj i).square]
    · intro j _ hj
      rw [h.bimod,← Matrix.mul_assoc,← Matrix.mul_assoc,h.disjoint i j hj.symm,
        Matrix.zero_mul,Matrix.zero_mul]
    · exact fun hn => False.elim (hn (mem_univ _))
  have h2 : E i * rankScalar E A = ((E i*A*E i).trace/(E i).trace) • E i := by
    rw [rankScalar,Matrix.mul_sum,sum_eq_single i]
    · rw [Matrix.mul_smul,(h.proj i).square]
    · intro j _ hj
      rw [Matrix.mul_smul,h.disjoint i j hj.symm,smul_zero]
    · exact fun hn => False.elim (hn (mem_univ _))
  rw [rankOff,map_sub,sub_add_eq_sub_sub,sub_sub_cancel,Matrix.mul_sub,h1,h2]

theorem Corners.off_norm (h : Corners E H σ) (hσ : 0 ≤ σ) (A : Matrix n n ℂ) :
    ‖H A - rankOff E H A‖ ≤ σ * ‖A‖ := by
  classical
  have ht : StackMaps E E := by
    refine ⟨fun i => ?_,fun i j hij => ?_,?_⟩
    · rw [(h.proj i).herm,(h.proj i).square]
    · rw [(h.proj j).herm,h.disjoint i j hij]
    · simp only [fun i => (h.proj i).herm,fun i => (h.proj i).square,h.total]
  apply le_of_sq_le_sq _ (by positivity)
  rw [ht.split_norm,mul_pow,ht.split_norm A,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [h.error,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have he := h.proj i
  have hl : E i * (E i*A*E i) = E i*A*E i := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he.square]
  have hr : E i*A*E i*E i = E i*A*E i := by rw [Matrix.mul_assoc,he.square]
  exact (h.scalar i _ hl hr).trans
    (mul_le_mul_of_nonneg_left (right_estimate he.herm he.bound _) hσ)

theorem Corners.off_delta (h : Corners E H σ) (hσ : 0 ≤ σ) {A : Matrix n n ℂ}
    (ha : OpBound A 1) :
    delta (rankOff E H A) (H A) ≤ σ := by
  have ht := norm_scaled_le zero_le_one ha
  rw [norm_scaled] at ht
  rw [rank_delta_symm,delta]
  refine (div_le_div_of_nonneg_right (h.off_norm hσ A) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hσ ht

end LinearTest.Internal.Improvement
