import Recovery.AlgebraKernel

/-! # Positive inverse bounds for discrete resolvent steps -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {A B D E F : Matrix n n ℂ} {r s : ℝ}

structure Lower (r : ℝ) (A : Matrix n n ℂ) : Prop where
  positive : 0 < r
  lower : (A - r • (1 : Matrix n n ℂ)).PosSemidef

namespace Lower

theorem initial (hr : 0 < r) : Lower r (r • (1 : Matrix n n ℂ)) :=
  ⟨hr,by rw [sub_self];exact PosSemidef.zero⟩

theorem update (ha : Lower r A) (hf : Projection F) (hs : 0 ≤ s) :
    Lower r (A + s • F) := by
  refine ⟨ha.positive,?_⟩
  rw [add_sub_right_comm]
  exact ha.lower.add (scale_pos hs hf.pos)

theorem pd (ha : Lower r A) : A.PosDef := by
  have h : (r • (1 : Matrix n n ℂ)).PosDef := by
    refine ⟨by rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_one],?_⟩
    intro x hx
    rw [smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
    exact mul_pos (lt_of_le_of_ne (Complex.zero_le_real.mpr ha.positive.le)
      (Complex.ofReal_ne_zero.mpr ha.positive.ne').symm) (PosDef.one.2 x hx)
  simpa using PosDef.posSemidef_add ha.lower h

theorem right (ha : Lower r A) : A * A⁻¹ = 1 :=
  mul_nonsing_inv _ ha.pd.det_pos.ne'.isUnit

theorem left (ha : Lower r A) : A⁻¹ * A = 1 :=
  nonsing_inv_mul _ ha.pd.det_pos.ne'.isUnit

theorem invpos (ha : Lower r A) : (A⁻¹).PosSemidef :=
  ha.pd.inv.posSemidef

theorem herm (ha : Lower r A) : (A⁻¹)ᴴ=A⁻¹ :=
  ha.invpos.isHermitian.eq

theorem squares (ha : Lower r A) : (A⁻¹ - r • (A⁻¹*A⁻¹)).PosSemidef := by
  have h := ha.lower.conjTranspose_mul_mul_same A⁻¹
  rwa [ha.herm,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,ha.left,Matrix.sub_mul,
    Matrix.one_mul,Matrix.smul_mul] at h

theorem upper (ha : Lower r A) (hs : s ≤ r) : (1 - s • A⁻¹).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - r • A⁻¹)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,ha.herm,
    Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul] at h
  have hu := h.add (scale_pos ha.positive.le ha.squares)
  rw [sub_add_cancel] at hu
  have ht := hu.add (scale_pos (sub_nonneg.mpr hs) ha.invpos)
  rwa [sub_smul,sub_add_sub_cancel] at ht

theorem inv_dist (ha : Lower r A) (hb : Lower r B) (h : B=A+s•F) :
    A⁻¹-B⁻¹ = s • (A⁻¹*F*B⁻¹) := by
  calc
    _ = A⁻¹ * (B-A) * B⁻¹ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,ha.left,Matrix.mul_assoc,hb.right,
        Matrix.mul_one,Matrix.one_mul]
    _ = _ := by rw [show B-A=s•F by rw [h,add_sub_cancel_left],Matrix.mul_smul,Matrix.smul_mul]

theorem inv_dist' (ha : Lower r A) (hb : Lower r B) (h : B=A+s•F) :
    A⁻¹-B⁻¹ = s • (B⁻¹*F*A⁻¹) := by
  calc
    _ = B⁻¹ * (B-A) * A⁻¹ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,hb.left,Matrix.mul_assoc,ha.right,
        Matrix.mul_one,Matrix.one_mul]
    _ = _ := by rw [show B-A=s•F by rw [h,add_sub_cancel_left],Matrix.mul_smul,Matrix.smul_mul]

theorem gain (ha : Lower r A) (hb : Lower r B) (h : B=A+s•F)
    (hf : Projection F) (hs : 0 ≤ s) (hsmall : 2*s ≤ r) :
    ((A⁻¹-B⁻¹) - (s/2) • (A⁻¹*F*A⁻¹)).PosSemidef := by
  have hq := scale_pos (by positivity : 0 ≤ s/2)
    ((hb.upper hsmall).mul_mul_conjTranspose_same (A⁻¹ * F))
  rw [conjTranspose_mul,ha.herm,hf.herm,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    ← Matrix.mul_assoc (A⁻¹*F),Matrix.mul_assoc A⁻¹ F F,hf.square,
    Matrix.mul_smul,Matrix.smul_mul] at hq
  have hu := ha.inv_dist hb h
  have hv := ha.inv_dist' hb h
  conv_rhs at hu => rw [show B⁻¹ = A⁻¹ - s • (B⁻¹*F*A⁻¹) by rw [← hv,sub_sub_cancel],
    Matrix.mul_sub,Matrix.mul_smul]
  rw [hu]
  simp only [smul_sub,smul_smul,Matrix.mul_assoc] at hq ⊢
  rw [show s/2*(2*s)=s*s by ring] at hq
  rw [sub_right_comm,← sub_smul,show s-s/2=s/2 by ring]
  exact hq

end Lower

end LinearTest.Internal.Improvement
