import Recovery.AlgebraInverse

/-! # A two-sided decrement for the weighted trace potential -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {A B D E F : Matrix n n ℂ} {r s : ℝ}

def cutSq (F X : Matrix n n ℂ) : ℝ := ‖X*F‖^2 + ‖F*X‖^2

omit [DecidableEq n] in
theorem cutSq_pos (F X : Matrix n n ℂ) : 0 ≤ cutSq F X := by unfold cutSq;positivity

theorem cutSq_bound (hf : Projection F) (X : Matrix n n ℂ) : cutSq F X ≤ 2 * ‖X‖^2 := by
  have h1 := hf.bound X
  have h2 := hf.bound Xᴴ
  rw [one_mul] at h1 h2
  have hn (Y : Matrix n n ℂ) : ‖Yᴴ‖ = ‖Y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [HS.sq_trace,HS.sq_trace,conjTranspose_conjTranspose,trace_mul_comm]
  rw [← hn (F * Xᴴ),conjTranspose_mul,conjTranspose_conjTranspose,hf.herm,hn] at h2
  rw [cutSq,two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h2 _) (pow_le_pow_left₀ (norm_nonneg _) h1 _)

theorem Lower.quad_upper (ha : Lower r A) (W : Matrix n n ℂ) :
    r^2 * quad A⁻¹ A⁻¹ W ≤ ‖W‖^2 := by
  have h := scale_pos ha.positive.le ha.invpos
  have ht := quad_mono h h (ha.upper le_rfl) (ha.upper le_rfl) W
  rwa [quad_scale,← sq,quad_norm] at ht

theorem Lower.quad_lower (ha : Lower r A) (W : Matrix n n ℂ) :
    r^2 * ‖A⁻¹*W*A⁻¹‖^2 ≤ quad A⁻¹ A⁻¹ W := by
  have h := posSemidef_conjTranspose_mul_self A⁻¹
  rw [ha.herm] at h
  have hp := scale_pos ha.positive.le h
  have ht := quad_mono hp hp ha.squares ha.squares W
  rwa [quad_scale,← sq,quad_herm ha.herm] at ht

theorem Lower.quad_drop (ha : Lower r A) (hb : Lower r B) (h : B=A+s•F)
    (hf : Projection F) (hs : 0 ≤ s) (hsmall : 2*s ≤ r) (W : Matrix n n ℂ) :
    s*r/4 * cutSq F (A⁻¹*W*A⁻¹) ≤ quad A⁻¹ A⁻¹ W - quad B⁻¹ B⁻¹ W := by
  have h1 := posSemidef_conjTranspose_mul_self A⁻¹
  rw [ha.herm] at h1
  have h2 := hf.pos.mul_mul_conjTranspose_same A⁻¹
  rw [ha.herm] at h2
  have h3 := scale_pos ha.positive.le h1
  have h4 := scale_pos (by positivity : 0 ≤ s/2) h2
  have hg := ha.gain hb h hf hs hsmall
  have hp : (A⁻¹-B⁻¹).PosSemidef := by simpa using hg.add h4
  have he := quad_mono h3 h4 ha.squares hg W
  have he' := quad_mono h4 h3 hg ha.squares W
  rw [quad_scale,quad_congr_right ha.herm hf] at he
  rw [quad_scale,quad_congr_left ha.herm hf] at he'
  unfold cutSq
  linarith only [he,he',quad_cost A⁻¹ B⁻¹ W hp hb.invpos]

omit [DecidableEq n] in
theorem sum_squares (X Y : Matrix n n ℂ) (s : ℝ) :
    ‖X‖^2 ≤ 2 * ‖X + s • Y‖^2 + 2 * s^2 * ‖Y‖^2 := by
  have h := norm_sub_le (X+s • Y) (s • Y)
  rw [add_sub_cancel_right] at h
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hp := sq_nonneg (‖X+s • Y‖ - ‖s • Y‖)
  have hs : ‖s • Y‖^2 = s^2 * ‖Y‖^2 := by
    rw [HS.sq_trace,HS.sq_trace,conjTranspose_smul,star_trivial,
      Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
      Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,sq,mul_assoc]
  linarith only [he,hp,hs]

theorem cutSq_sum (hf : Projection F) (X Y : Matrix n n ℂ) (s : ℝ) :
    cutSq F X ≤ 2 * cutSq F (X + s • Y) + 4*s^2 * ‖Y‖^2 := by
  have h := mul_le_mul_of_nonneg_left (cutSq_bound hf Y) (sq_nonneg s)
  unfold cutSq at h ⊢
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul]
  linarith only [h,sum_squares (X*F) (Y*F) s,sum_squares (F*X) (F*Y) s]

theorem Lower.quad_shift (ha : Lower r A) (hb : Lower r B) (h : B=A+s•F)
    (hf : Projection F) (hs : 0 ≤ s) (hsmall : 2*s ≤ r) (W V : Matrix n n ℂ) :
    r * quad B⁻¹ B⁻¹ (W + s • V) + s*r^2/8 * cutSq F (A⁻¹*W*A⁻¹) ≤
      r * quad A⁻¹ A⁻¹ (W + s • V) + s * ‖V‖^2 := by
  have hr := ha.positive
  have hz := ha.quad_drop hb h hf hs hsmall (W + s • V)
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul] at hz
  let X := A⁻¹*W*A⁻¹
  let Y := A⁻¹*V*A⁻¹
  have hY : s^2 * (r^2 * ‖Y‖^2) ≤ ‖V‖^2 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs (by linarith : s ≤ r) 2)
      (by positivity : 0 ≤ r^2 * ‖Y‖^2)).trans ?_
    exact (mul_le_mul_of_nonneg_left (ha.quad_lower V) (sq_nonneg r)).trans (ha.quad_upper V)
  have ht := cutSq_sum hf X Y s
  unfold X Y at ht
  unfold Y at hY
  linarith only [mul_le_mul_of_nonneg_left hz hr.le,
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ s*r^2),
    mul_le_mul_of_nonneg_left hY hs, mul_nonneg hs (sq_nonneg ‖V‖)]

end LinearTest.Internal.Improvement
