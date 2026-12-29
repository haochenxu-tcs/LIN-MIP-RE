import Recovery.AlgebraClip

/-! # Intertwining defect under spectral clipping -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A Y B Z : Matrix m n ℂ} {D : Matrix n n ℂ}

omit [DecidableEq m] in
theorem contract_direction (hz : (1-Zᴴ*Z).PosSemidef) (hd : D.PosSemidef)
    (hy : (Yᴴ*Y)*D=D) : 0 ≤ pairing (Y-Z) (Y*D) := by
  have h1 := tr_prod_pos (posSemidef_conjTranspose_mul_self (Y-Z)) hd
  have h2 := tr_prod_pos hz hd
  have hs : (Yᴴ*Z*D).trace.re = (Zᴴ*Y*D).trace.re := by
    rw [← Complex.conj_re (Yᴴ*Z*D).trace,← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,conjTranspose_mul,hd.isHermitian.eq,
      conjTranspose_conjTranspose,trace_mul_comm D]
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,hy,trace_sub,trace_sub,trace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,hs] at h1
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at h2
  rw [pairing,conjTranspose_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hy,trace_sub,Complex.sub_re]
  linarith only [h1,h2]

theorem Clipped.distance (ha : Clipped A Y) (hb : Clipped B Z) :
    ‖Y-Z‖^2 ≤ ‖A-B‖^2 := by
  obtain ⟨D,hd,hY,rfl⟩ := ha.normal
  obtain ⟨E,he,hZ,rfl⟩ := hb.normal
  have h : 0 ≤ pairing (Y-Z) (Y*D-Z*E) := by
    have h1 := contract_direction hb.le_one hd hY
    have h2 := contract_direction ha.le_one he hZ
    rw [← neg_sub Y Z,pairing,conjTranspose_neg,Matrix.neg_mul,trace_neg,
      Complex.neg_re] at h2
    rw [pairing,Matrix.mul_sub,trace_sub,Complex.sub_re]
    unfold pairing at h1
    linarith only [h1,h2]
  have hp (X W : Matrix m n ℂ) : ‖X+W‖^2 = ‖X‖^2+‖W‖^2+2*pairing X W := by
    have hs := pairing_symm X W
    unfold pairing at hs ⊢
    rw [HS.sq_trace,HS.sq_trace,HS.sq_trace,conjTranspose_add,Matrix.add_mul,
      Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_add,
      Complex.add_re,Complex.add_re,Complex.add_re,hs]
    ring
  rw [show Y+Y*D-(Z+Z*E)=Y-Z+(Y*D-Z*E) by abel,hp]
  linarith only [h,sq_nonneg ‖Y*D-Z*E‖]

theorem Clipped.left (ha : Clipped A Y) (v : unitaryGroup m ℂ) :
    Clipped (v.val*A) (v.val*Y) := by
  have h : (v.val*Y)ᴴ * (v.val*Y) = Yᴴ*Y := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc v.valᴴ,
      show v.valᴴ*v.val=1 from v.property.1,Matrix.one_mul]
  obtain ⟨D,hd,hY,hA⟩ := ha.normal
  exact ⟨by rw [h];exact ha.le_one,D,hd,by rw [h,hY],
    by rw [hA,Matrix.mul_add,Matrix.mul_assoc]⟩

theorem Clipped.right (ha : Clipped A Y) (u : unitaryGroup n ℂ) :
    Clipped (A*u.val) (Y*u.val) := by
  have h (X Z : Matrix n n ℂ) :
      (u.valᴴ*X*u.val)*(u.valᴴ*Z*u.val)=u.valᴴ*(X*Z)*u.val := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u.val u.valᴴ,show u.val*u.valᴴ=1 from u.property.2,Matrix.one_mul]
  have hu : (Y*u.val)ᴴ * (Y*u.val) = u.valᴴ*(Yᴴ*Y)*u.val := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨D,hd,hY,hA⟩ := ha.normal
  refine ⟨?_,u.valᴴ*D*u.val,hd.conjTranspose_mul_mul_same u.val,?_,?_⟩
  · have hs := ha.le_one.conjTranspose_mul_mul_same u.val
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      show u.valᴴ*u.val=1 from u.property.1] at hs
    rw [hu]
    exact hs
  · rw [hu,h,hY]
  · rw [hA,Matrix.add_mul,Matrix.mul_assoc Y D]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u.val u.valᴴ,show u.val*u.valᴴ=1 from u.property.2,Matrix.one_mul]

theorem Clipped.intertwine (ha : Clipped A Y) (v : unitaryGroup m ℂ) (u : unitaryGroup n ℂ) :
    ‖v.val*Y - Y*u.val‖^2 ≤ ‖v.val*A - A*u.val‖^2 :=
  (ha.left v).distance (ha.right u)

end LinearTest.Internal.Improvement
