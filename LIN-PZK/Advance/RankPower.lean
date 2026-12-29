import Advance.RankExpand

/-! Coordinate estimates for the lazy walk in Frobenius norm. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Adjoint Center
open scoped BigOperators
attribute [local instance] Matrix.frobeniusNormedSpace

omit [DecidableEq n] in
theorem rank_half_sq (A B : Matrix n n ℂ) :
    ‖halfSum A B‖^2 = (‖A‖^2 + ‖B‖^2)/2 - ‖A-B‖^2 / 4 := by
  rw [halfSum,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow]
  simp only [HS.sq_trace,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,
    Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

theorem rank_pair_drop (v : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖matrixPair v A‖^2 ≤ ‖A‖^2 - ‖v.val*A-A*v.val‖^2 / 4 := by
  have hn (w : unitaryGroup n ℂ) : ‖act w A‖=‖A‖ := by rw [act,HS.right,HS.left]
  have hv : ‖A-act v A‖ = ‖v.val*A-A*v.val‖ := by
    rw [norm_sub_rev,← HS.right v (act v A-A),Matrix.sub_mul,act,
      Matrix.mul_assoc _ (v⁻¹).val v.val,show (v⁻¹).val*v.val=1 from v.property.1,Matrix.mul_one]
  have hi : ‖A-act v⁻¹ A‖ = ‖v.val*A-A*v.val‖ := by
    rw [← HS.left v (A-act v⁻¹ A),Matrix.mul_sub,act,inv_inv,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,show v.val*(v⁻¹).val=1 from v.property.2,Matrix.one_mul]
  unfold matrixPair
  rw [rank_half_sq,rank_half_sq,rank_half_sq,hv,hi,hn,hn]
  exact (sub_le_self _ (by positivity)).trans_eq (by ring)

theorem rank_walk_drop (v : J → unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖lazyMatrix v A‖^2 ≤ ‖A‖^2 - boundary v A := by
  rw [lazyMatrix_mean,boundary,lazy_energy_matrix]
  refine (sq_mean_le _).trans ?_
  have h := expect_le_expect (s:=univ) (fun j _ => rank_pair_drop (v j) A)
  simpa only [expect_sub_distrib,Fintype.expect_const,expect_div] using h

theorem rank_walk_lip (v : J → unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    ‖lazyMatrix v A - lazyMatrix v B‖ ≤ ‖A-B‖ := by
  rw [← map_sub]
  exact le_of_sq_le_sq ((rank_walk_drop _ _).trans (sub_le_self _ (boundary_pos _ _)))
    (norm_nonneg _)

private theorem rank_pair_edit (v w : unitaryGroup n ℂ) {A : Matrix n n ℂ}
    (ha : OpBound A 1) :
    ‖matrixPair v A - matrixPair w A‖ ≤ ‖v.val-w.val‖ := by
  have hi : ‖(v⁻¹).val - (w⁻¹).val‖ = ‖v.val-w.val‖ := by
    change ‖v.valᴴ-w.valᴴ‖ = _
    rw [← conjTranspose_sub,frobenius_norm_conjTranspose]
  have hx (x y : unitaryGroup n ℂ) :
      ‖halfSum A (act x A)-halfSum A (act y A)‖ ≤ ‖x.val-y.val‖ := by
    rw [halfSum,halfSum,← smul_sub,add_sub_add_left_eq_sub,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [act_dist x y ha]
  unfold matrixPair
  change ‖(1/2:ℝ) • (halfSum A (act v A) + halfSum A (act v⁻¹ A)) -
      (1/2:ℝ) • (halfSum A (act w A) + halfSum A (act w⁻¹ A))‖ ≤ _
  rw [← smul_sub,add_sub_add_comm,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := (norm_add_le ..).trans (add_le_add (hx v w) (hx v⁻¹ w⁻¹))
  rw [hi] at h
  linarith only [h]

theorem rank_walk_edit (v w : J → unitaryGroup n ℂ) {A : Matrix n n ℂ}
    (ha : OpBound A 1) :
    ‖lazyMatrix v A - lazyMatrix w A‖^2 ≤ 4 * raw w v 1 := by
  rw [lazyMatrix_mean,lazyMatrix_mean,mean,mean,← smul_sub,← sum_sub_distrib]
  refine (sq_mean_le (fun j => matrixPair (v j) A - matrixPair (w j) A)).trans ?_
  rw [expect_eq_sum_div_card,card_univ,raw]
  simp only [Matrix.one_mul,Matrix.mul_one]
  conv_rhs => rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (rank_pair_edit (v j) (w j) ha) 2)
    (Nat.cast_nonneg _)

theorem rank_power_edit (v w : J → unitaryGroup n ℂ) {A : Matrix n n ℂ}
    (ha : OpBound A 1) (b : ℕ) :
    delta ((lazyMatrix v ^ b) A) ((lazyMatrix w ^ b) A) ^ 2 ≤
      (b : ℝ)^2 * (4 * defect w v 1) := by
  have h (m : ℕ) : ‖(lazyMatrix v ^ m) A - (lazyMatrix w ^ m) A‖ ≤
      (m : ℝ) * Real.sqrt (4 * raw w v 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ' (lazyMatrix w),Module.End.mul_apply,Module.End.mul_apply,
        Nat.cast_succ,add_mul,one_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (lazyMatrix v ((lazyMatrix w ^ m) A)) _).trans ?_
      exact add_le_add ((rank_walk_lip _ _ _).trans ih)
        (Real.le_sqrt_of_sq_le (rank_walk_edit v w (power_bound w m ha)))
  rw [delta_sq,defect_raw,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he := pow_le_pow_left₀ (norm_nonneg _) (h b) 2
  rw [mul_pow,Real.sq_sqrt ((sq_nonneg _).trans (rank_walk_edit v w ha))] at he
  exact he

theorem rank_double_walk (u : J → unitaryGroup n ℂ) :
    lazyMatrix (fun j : J × Bool => u j.1) = lazyMatrix u := by
  apply LinearMap.ext
  intro A
  rw [lazyMatrix_mean,lazyMatrix_mean,mean,mean,Fintype.sum_prod_type,
    Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  simp only [sum_const,card_univ,Fintype.card_bool,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_ofNat,← Finset.smul_sum,smul_smul]
  rw [mul_inv, mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),mul_one]

omit [Nonempty J] in
theorem rank_double_defect (u w : J → unitaryGroup n ℂ) :
    defect (fun j : J × Bool => u j.1) (fun j => w j.1) 1 = defect u w 1 := by
  rw [defect,defect,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    Nat.cast_mul,← Finset.mul_sum]
  ring

end LinearTest.Internal.Improvement
