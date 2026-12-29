import Advance.BlockPush

/-! # A simultaneous error bound for all initial spaces of a reducing family
The same tuple w is used on every block. The total comparison error
is independent of the number of blocks. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


variable {Y : I → Matrix n n ℂ}

/-- The Bessel inequality for the partial isometries. -/
theorem initial_bessel (hc : Projection (1-∑ i, initialProj Y i))
    (X : Matrix n n ℂ) : (∑ i, ‖Y i * X‖^2) ≤ ‖X‖^2 := by
  have h := tr_pos (hc.pos.conjTranspose_mul_mul_same X)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,trace_sub,Complex.sub_re,
    Matrix.mul_sum,Matrix.sum_mul,trace_sum,Complex.re_sum] at h
  rw [HS.sq_trace]
  refine le_trans (sum_le_sum fun i _ => ?_) (sub_nonneg.mp h)
  rw [HS.sq_trace,conjTranspose_mul,initialProj,← Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ]

theorem initial_change (hc : Projection (1-∑ i, initialProj Y i))
    (w u : unitaryGroup n ℂ) :
    (∑ i, ‖u.val*Y i-Y i*w.val‖^2) ≤
      2 * (∑ i, ‖u.val*Y i-Y i*u.val‖^2) + 2 * ‖w.val*1-1*u.val‖^2 := by
  rw [Matrix.mul_one,Matrix.one_mul,norm_sub_rev w.val u.val]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (initial_bessel hc (u.val-w.val)) (by norm_num : (0:ℝ) ≤ 2)))
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have he : u.val*Y i-Y i*w.val =
      u.val*Y i-Y i*u.val+Y i*(u.val-w.val) := by rw [Matrix.mul_sub];abel
  rw [he]
  let A := u.val*Y i-Y i*u.val
  let D := Y i*(u.val-w.val)
  change ‖A+D‖^2 ≤ 2*‖A‖^2+2*‖D‖^2
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A D) 2,
    sq_nonneg (‖A‖-‖D‖)]

omit [Nonempty J] in
theorem initial_change_sum (hc : Projection (1-∑ i, initialProj Y i))
    (w u : J → unitaryGroup n ℂ) :
    (∑ i, raw w u (Y i)) ≤ 2 * (∑ i, raw u u (Y i)) + 2 * raw u w 1 := by
  simp only [raw,← Finset.sum_div,← mul_div_assoc,← add_div]
  rw [sum_comm,sum_comm (s:=(univ : Finset I)),Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => initial_change hc (w j) (u j))
    (Nat.cast_nonneg _)) (by norm_num)

/-- Quantitative version of ALT (4.12), including the corner mismatch. -/
theorem blockError_sum [Nonempty n] {η t : ℝ} {B : I → Matrix n n ℂ}
    (hc : Projection (1-∑ i, initialProj Y i)) (w u : J → unitaryGroup n ℂ)
    (hy : totalDefect u Y ≤ 3456 * η^2)
    (hw : defect u w 1 ≤ 27648 * η^2)
    (hl : (∑ i, ((1-B i) * (Y i * (Y i)ᴴ)).trace.re) ≤ 3*η * Fintype.card n / t^2) :
    (∑ i, blockError w u (Y i) (B i)) ≤
      (248832 * η^2 + 6*η / t^2) * Fintype.card n := by
  have hn : 0 < (Fintype.card n : ℝ) := by positivity
  simp only [totalDefect,defect_raw,← sum_div] at hy hw
  rw [div_le_iff₀ hn] at hy hw
  simp only [blockError,sum_add_distrib,← Finset.mul_sum]
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [initial_change_sum hc w u,hy,hw,hl]

end LinearTest.Internal.Improvement
