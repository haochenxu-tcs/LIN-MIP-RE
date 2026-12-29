import Advance.BlockCost
import Advance.BlockPartition

/-! # Preservation of compressed cut bounds by midpoint realization -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


attribute [local instance] Matrix.frobeniusNormedSpace
variable {X : Matrix n n ℂ} {w : J → unitaryGroup n ℂ}
  {v : J × Bool → unitaryGroup n ℂ}

omit [DecidableEq n] in
theorem midpoint_jensen {A B D : Matrix n n ℂ} (he : A+B=D+D) :
    2*‖D‖^2 ≤ ‖A‖^2+‖B‖^2 := by
  have hh := norm_add_le A B
  rw [he,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
  linarith only [pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg (‖A‖-‖B‖)]

theorem compressed_le_midpoint (hv : ∀ j, Commute (v j).val P)
    (hm : ∀ j, P*((v (j,false)).val+(v (j,true)).val)=
      P*(w j).val*P+P*(w j).val*P)
    (hl : P*X=X) (hr : X*P=X) :
    compressedBoundary w P X ≤ boundary v X := by
  have h1 (j) : (v j).val*X=P*(v j).val*X := by
    rw [← (hv j).eq,Matrix.mul_assoc,hl]
  have h2 (j) : X*(v j).val=X*(P*(v j).val) := by rw [← Matrix.mul_assoc,hr]
  have h3 (j : J) :
      2*‖bracket (P*(w j).val*P) X‖^2 ≤
      ∑ b, ‖(v (j,b)).val * X - X * (v (j,b)).val‖^2 := by
    rw [Fintype.sum_bool,add_comm]
    apply midpoint_jensen
    have he := hm j
    rw [Matrix.mul_add] at he
    rw [h1 (j,false),h1 (j,true),h2 (j,false),h2 (j,true),
      sub_add_sub_comm,← Matrix.add_mul,← Matrix.mul_add X,he,
      Matrix.add_mul,Matrix.mul_add,bracket,sub_add_sub_comm]
  have hg := sum_le_sum (s:=univ) fun j _ => h3 j
  rw [← Finset.mul_sum] at hg
  rw [compressedBoundary,boundary_raw,raw,Fintype.sum_prod_type,
    Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← div_div,div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact hg

end LinearTest.Internal.Improvement
