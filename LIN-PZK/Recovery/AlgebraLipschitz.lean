import Recovery.AlgebraStretch

/-! # Nonexpansiveness of the polar map above the unit cutoff

For two matrices with nonzero singular values at least one, expansion
from their partial polar factors has nonnegative pairing with the
difference of those factors. This proof allows unequal supports. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A Y B Z : Matrix m n ℂ} {D : Matrix n n ℂ}

def pairing (X Y : Matrix m n ℂ) := (Xᴴ * Y).trace.re

theorem pairing_symm (X Y : Matrix m n ℂ) : pairing X Y = pairing Y X := by
  rw [pairing,pairing,← Complex.conj_re (Xᴴ*Y).trace,← Complex.star_def,
    ← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]

theorem pair_direction (hz : Projection (Zᴴ*Z)) (hd : D.PosSemidef)
    (hy : (Yᴴ*Y)*D=D) : 0 ≤ pairing (Y-Z) (Y*D) := by
  have h1 := tr_prod_pos (posSemidef_conjTranspose_mul_self (Y-Z)) hd
  have h2 := tr_prod_pos (hz.sub Projection.one (Matrix.mul_one _)).pos hd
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

theorem Stretch.distance (ha : Stretch A Y) (hb : Stretch B Z) :
    ‖Y-Z‖^2 ≤ ‖A-B‖^2 := by
  obtain ⟨D,hd,hY,rfl⟩ := ha.expand
  obtain ⟨E,he,hZ,rfl⟩ := hb.expand
  have h : 0 ≤ pairing (Y-Z) (Y*D-Z*E) := by
    have h1 := pair_direction hb.initial hd hY
    have h2 := pair_direction ha.initial he hZ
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

theorem Stretch.left (ha : Stretch A Y) (v : unitaryGroup m ℂ) :
    Stretch (v.val*A) (v.val*Y) := by
  have h : (v.val*Y)ᴴ * (v.val*Y) = Yᴴ*Y := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc v.valᴴ,
      show v.valᴴ*v.val=1 from v.property.1,Matrix.one_mul]
  obtain ⟨D,hd,hY,hA⟩ := ha.expand
  exact ⟨by rw [h];exact ha.initial,D,hd,by rw [h,hY],
    by rw [hA,Matrix.mul_add,Matrix.mul_assoc]⟩

theorem Stretch.right (ha : Stretch A Y) (u : unitaryGroup n ℂ) :
    Stretch (A*u.val) (Y*u.val) := by
  have h (X Z : Matrix n n ℂ) :
      (u.valᴴ*X*u.val)*(u.valᴴ*Z*u.val)=u.valᴴ*(X*Z)*u.val := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u.val u.valᴴ,show u.val*u.valᴴ=1 from u.property.2,Matrix.one_mul]
  have hu : (Y*u.val)ᴴ * (Y*u.val) = u.valᴴ*(Yᴴ*Y)*u.val := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨D,hd,hY,hA⟩ := ha.expand
  refine ⟨?_,u.valᴴ*D*u.val,hd.conjTranspose_mul_mul_same u.val,?_,?_⟩
  · rw [hu]
    refine ⟨?_,by rw [h,ha.initial.square]⟩
    rw [conjTranspose_mul,conjTranspose_mul,ha.initial.herm,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  · rw [hu,h,hY]
  · rw [hA,Matrix.add_mul,Matrix.mul_assoc Y D]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u.val u.valᴴ,show u.val*u.valᴴ=1 from u.property.2,Matrix.one_mul]

theorem Stretch.intertwine (ha : Stretch A Y) (v : unitaryGroup m ℂ) (u : unitaryGroup n ℂ) :
    ‖v.val*Y - Y*u.val‖^2 ≤ ‖v.val*A - A*u.val‖^2 :=
  (ha.left v).distance (ha.right u)

end LinearTest.Internal.Improvement
