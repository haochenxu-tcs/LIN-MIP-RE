import Recovery.AlgebraQuant

/-! # The logarithmic orthogonalization rate -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I J m : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
  [Fintype m] [DecidableEq m] {q : I → Matrix m m ℂ}

theorem rate_scale {t : ℝ} (ht : 1 ≤ t) :
    let a := Real.exp (-(4*t))
    a ≤ 1 / Real.sqrt t ∧ bound a t (Real.exp (-(48*t))) ≤ 108 / Real.sqrt t := by
  intro a
  have hp : 0 < a := Real.exp_pos _
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht'
  have he : Real.exp (4*t) * a = 1 := by unfold a;rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hm : a ≤ 1 / Real.sqrt t := by
    have hl : Real.sqrt t ≤ t := by nlinarith only [Real.sq_sqrt ht'.le,ht,hr]
    have hx : Real.sqrt t ≤ Real.exp (4*t) := by
      linarith only [hl,ht,Real.add_one_le_exp (4*t)]
    rw [le_div_iff₀ hr,mul_comm a]
    exact (mul_le_mul_of_nonneg_right hx hp.le).trans_eq he
  have hs : Real.exp (-(48*t)) = a^12 := by
    unfold a
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h2 : ((2*a^8+8)*a^12+a^12/2) / a^10 ≤ 21/2*a^2 := by
    rw [div_le_iff₀ (by positivity)]
    have hx := mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=8) hp.le h1)
      (pow_nonneg hp.le 12)
    linarith only [hx]
  have h3 : Real.exp (4*t) * (21/2*a^2) = 21/2*a := by
    linear_combination 21/2 * a * he
  have h4 : a^12 ≤ a := by
    simpa only [← pow_succ,one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=11) hp.le h1) hp.le
  refine ⟨hm,?_⟩
  rw [bound,hs]
  have hx := (mul_le_mul_of_nonneg_left h2 (Real.exp_pos (4*t)).le).trans_eq h3
  simp only [div_eq_mul_inv] at hx hm ⊢
  linarith only [h4,hm,hx]

theorem orthogonalize_exp (hq : ∀ i, Projection (q i))
    (hsize : (∑ i, (q i).trace.re) ≤ 3 * Fintype.card m)
    (u : J → unitaryGroup m ℂ) {t : ℝ}
    (hs : totalDefect u q ≤ Real.exp (-(48*t))) (ht : 1 ≤ t) :
    ∃ V : I → Matrix m m ℂ, Orthogonalizes q V ∧
      (1-∑ i, initialProj V i).trace.re ≤ deficiency (positive_sum hq) +
        3 / Real.sqrt t * Fintype.card m ∧
      totalDefect u V ≤ 108 / Real.sqrt t ∧ totalDefect u (initialProj V) ≤ 432 / Real.sqrt t := by
  obtain ⟨V,hV,hc,h1,h2⟩ := orthogonalize hq hsize u hs (Real.exp_pos (-(4*t))) ht
  obtain ⟨ha,hb⟩ := rate_scale ht
  refine ⟨V,hV,?_,h1.trans hb,?_⟩
  · refine hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
    rw [show 3 / Real.sqrt t = 3 * (1 / Real.sqrt t) by ring]
    exact mul_le_mul_of_nonneg_left ha (by norm_num)
  · refine h2.trans (mul_le_mul_of_nonneg_left hb (by norm_num) |>.trans ?_)
    exact le_of_eq (by ring)

theorem orthogonalize_log (hq : ∀ i, Projection (q i))
    (hsize : (∑ i, (q i).trace.re) ≤ 3 * Fintype.card m)
    (u : J → unitaryGroup m ℂ) {s : ℝ} (hs : totalDefect u q ≤ s)
    (hp : 0 < s) (hu : s ≤ Real.exp (-48)) :
    ∃ V : I → Matrix m m ℂ, Orthogonalizes q V ∧
      (1-∑ i, initialProj V i).trace.re ≤ deficiency (positive_sum hq) +
        3 / Real.sqrt (Real.log (1/s)/48) * Fintype.card m ∧
      totalDefect u V ≤ 108 / Real.sqrt (Real.log (1/s)/48) ∧
      totalDefect u (initialProj V) ≤ 432 / Real.sqrt (Real.log (1/s)/48) := by
  let t := Real.log (1/s)/48
  have he : -(48*t) = Real.log s := by
    unfold t
    rw [one_div,Real.log_inv]
    ring
  have ht : 1 ≤ t := by
    have hl := Real.log_le_log hp hu
    rw [Real.log_exp] at hl
    linarith only [hl,he]
  exact orthogonalize_exp hq hsize u (by rw [he,Real.exp_log hp];exact hs) ht

end LinearTest.Internal.Improvement
