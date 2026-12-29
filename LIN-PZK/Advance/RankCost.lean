import Advance.RankExpand

/-! Explicit cost of the two successive changes of generators. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

omit [Nonempty J] in
theorem rank_defect_tri (u w v : J → unitaryGroup n ℂ) :
    defect u v 1 ≤ 2 * defect u w 1 + 2 * defect w v 1 := by
  simp only [defect,Matrix.mul_one,Matrix.one_mul,← mul_div_assoc,
    ← add_div,Finset.mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
    (v j).val (w j).val (u j).val) 2
  linarith only [h,sq_nonneg (‖(v j).val-(w j).val‖-‖(w j).val-(u j).val‖)]

def rankA (κ : ℝ) := (κ/1024)/4

def rankCost (κ : ℝ) :=
  2 * 27648 + 2 * ((248832+6/(κ/512)^2) * (1/8+16/rankA κ) + 11)

theorem rank_cost_pos (hk : 0 < κ) : 0 < rankCost κ := by
  unfold rankCost rankA
  positivity

theorem rank_cost_est [Nonempty n] {I : Type} [Fintype I] {ξ : I → ℝ} {P : I → Matrix n n ℂ}
    {u w : J → unitaryGroup n ℂ} {v : J × Bool → unitaryGroup n ℂ}
    (hk : 0 < κ) (hp : 0 < η) (hη : η ≤ 1)
    (hdup : defect (fun j : J × Bool => u j.1) (fun j => w j.1) 1 = defect u w 1)
    (hdef : defect u w 1 ≤ 27648 * η^2)
    (hξ : (∑ i, ξ i) ≤ (248832 * η^2 + 6*η / (κ/512)^2) * Fintype.card n)
    (ht : (1-∑ i, P i).trace.re ≤ 11*η * Fintype.card n)
    (hw : raw (fun j : J × Bool => w j.1) v 1 ≤
      (∑ i, ξ i)/8 + (1-∑ i, P i).trace.re + 16*(∑ i, ξ i)/rankA κ) :
    defect (fun j : J × Bool => u j.1) v 1 ≤ rankCost κ * η := by
  have hd : 0 < (Fintype.card n : ℝ) := by positivity
  have ha : 0 < rankA κ := by unfold rankA; positivity
  have hη' : η^2 ≤ η := pow_le_of_le_one hp.le hη (by decide)
  have hw' : defect (fun j : J × Bool => w j.1) v 1 ≤
      ((248832+6/(κ/512)^2) * (1/8+16/rankA κ) + 11) * η := by
    rw [defect_raw,div_le_iff₀ hd]
    have hξ' : (∑ i, ξ i) ≤ (248832+6/(κ/512)^2) * η * Fintype.card n := by
      rw [div_eq_mul_inv (6*η)] at hξ
      rw [div_eq_mul_inv 6]
      linarith only [hξ,mul_le_mul_of_nonneg_right hη' hd.le]
    rw [div_eq_mul_inv (16 * _)] at hw
    rw [div_eq_mul_inv 16]
    linarith only [hw,ht,mul_le_mul_of_nonneg_right hξ'
      (show 0 ≤ 1/8+16*(rankA κ)⁻¹ by positivity)]
  have h := rank_defect_tri (fun j : J × Bool => u j.1) (fun j => w j.1) v
  rw [hdup] at h
  unfold rankCost
  linarith only [h,hdef,hη',hw']

end LinearTest.Internal.Improvement
