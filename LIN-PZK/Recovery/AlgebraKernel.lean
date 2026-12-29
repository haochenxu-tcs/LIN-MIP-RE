import Recovery.AlgebraProjection

/-! # The weighted trace form for the resolvent potential -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {n : Type} [Fintype n] [DecidableEq n]
  {A B D E F W : Matrix n n ℂ} {c : ℝ}

omit [DecidableEq n] in
theorem scale_pos (hc : 0 ≤ c) (ha : A.PosSemidef) : (c • A).PosSemidef := by
  constructor
  · rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,ha.isHermitian.eq]
  · intro w
    rw [smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr hc) (ha.2 w)

theorem tr_pos (ha : A.PosSemidef) : 0 ≤ A.trace.re := by
  rw [trace,Complex.re_sum]
  apply sum_nonneg
  intro i _
  have he : star (Pi.single i (1 : ℂ) : n → ℂ) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  have hi : 0 ≤ A i i := by simpa [he] using ha.2 (Pi.single i 1)
  exact (Complex.nonneg_iff.mp hi).1

theorem tr_prod_pos (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  obtain ⟨X,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp ha
  have h := tr_pos (hb.mul_mul_conjTranspose_same X)
  rwa [trace_mul_comm,← Matrix.mul_assoc] at h

def quad (D E W : Matrix n n ℂ) : ℝ := (Wᴴ * D * W * E).trace.re

theorem quad_pos (hd : D.PosSemidef) (he : E.PosSemidef) (W : Matrix n n ℂ) :
    0 ≤ quad D E W :=
  tr_prod_pos (hd.conjTranspose_mul_mul_same W) he

theorem quad_norm (W : Matrix n n ℂ) : quad 1 1 W = ‖W‖^2 := by
  rw [quad,Matrix.mul_one,Matrix.mul_one,HS.sq_trace]

omit [DecidableEq n] in
theorem quad_factor (D E W : Matrix n n ℂ) :
    quad (Dᴴ*D) (E*Eᴴ) W = ‖D * W * E‖^2 := by
  rw [HS.sq_trace,conjTranspose_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc,quad]
  rw [trace_mul_comm Eᴴ]
  simp only [Matrix.mul_assoc]

theorem quad_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hd : (D-A).PosSemidef) (he : (E-B).PosSemidef) (W : Matrix n n ℂ) :
    quad A B W ≤ quad D E W := by
  have h1 := quad_pos hd hb W
  have h2 := quad_pos (show D.PosSemidef by simpa using hd.add ha) he W
  simp only [quad,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re] at *
  linarith only [h1,h2]

theorem quad_scale (c d : ℝ) (D E W : Matrix n n ℂ) :
    quad (c • D) (d • E) W = c * d * quad D E W := by
  simp only [quad,Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]
  ring

theorem quad_cost (D E W : Matrix n n ℂ) (hd : (D-E).PosSemidef) (he : E.PosSemidef) :
    quad D (D-E) W + quad (D-E) D W ≤ 2 * (quad D D W - quad E E W) := by
  have h := quad_pos hd he W
  have h' := quad_pos he hd W
  simp only [quad,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re] at h h' ⊢
  linarith only [h,h']

theorem quad_congr_right (hd : Dᴴ = D) (hf : Projection F) (W : Matrix n n ℂ) :
    quad (D*D) (D*F*D) W = ‖D * W * D * F‖^2 := by
  have h := quad_factor D (D * F) W
  rwa [conjTranspose_mul,hd,hf.herm,← Matrix.mul_assoc (D*F),Matrix.mul_assoc D F F,
    hf.square,← Matrix.mul_assoc (D*W)] at h

theorem quad_congr_left (hd : Dᴴ = D) (hf : Projection F) (W : Matrix n n ℂ) :
    quad (D*F*D) (D*D) W = ‖F * (D * W * D)‖^2 := by
  have h := quad_factor (F * D) D W
  rw [conjTranspose_mul,hd,hf.herm,← Matrix.mul_assoc (D*F),Matrix.mul_assoc D F F,
    hf.square] at h
  simpa only [Matrix.mul_assoc] using h

theorem quad_herm (hd : Dᴴ = D) (W : Matrix n n ℂ) :
    quad (D*D) (D*D) W = ‖D*W*D‖^2 := by
  simpa only [hd] using quad_factor D D W

end LinearTest.Internal.Improvement
