import Advance.BlockLimit

/-! # Energy of the polar test of a high mode -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}

variable {Q A W : Matrix n n ℂ} {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
  {σ μ ρ : ℝ}
attribute [local instance] Matrix.frobeniusNormedSpace

open Center
variable {X Y : Matrix n n ℂ}

theorem channel_norm (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ*A) - (F A)ᴴ*F A).PosSemidef) (X : Matrix n n ℂ) :
    ‖F X‖ ≤ ‖X‖ := by
  have ht := tr_pos (hs X)
  rw [trace_sub,Complex.sub_re,hf.trace,← HS.sq_trace,← HS.sq_trace] at ht
  exact le_of_sq_le_sq (sub_nonneg.mp ht) (norm_nonneg _)

theorem energy_range (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ*A) - (F A)ᴴ*F A).PosSemidef) (X : Matrix n n ℂ) :
    0 ≤ Cheeger.energy F X ∧ Cheeger.energy F X ≤ 2*‖X‖^2 := by
  have hb := (pairing_bound X (F X)).trans
    (mul_le_mul_of_nonneg_left (channel_norm hf hs X) (norm_nonneg _))
  have hb' := pairing_bound X (-F X)
  rw [norm_neg,pairing,Matrix.mul_neg,trace_neg,Complex.neg_re] at hb'
  have ha := hb'.trans (mul_le_mul_of_nonneg_left (channel_norm hf hs X) (norm_nonneg _))
  rw [Cheeger.energy,Matrix.mul_sub,trace_sub,Complex.sub_re,← HS.sq_trace]
  unfold pairing at hb
  constructor <;> linarith only [ha,hb]

theorem energy_polar (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ*A) - (F A)ᴴ*F A).PosSemidef)
    (he : F V=μ • V) (hm : 1-ρ ≤ μ)
    (hd : ‖V-X‖^2 ≤ 4*ρ*‖V‖^2) :
    Cheeger.energy F X ≤ 18*ρ*‖V‖^2 := by
  have hv : Cheeger.energy F V ≤ ρ*‖V‖^2 := by
    rw [Cheeger.energy,he,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,
      Complex.sub_re,Complex.smul_re,smul_eq_mul,← HS.sq_trace]
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg ‖V‖)]
  have hp (A B : Matrix n n ℂ) : Cheeger.energy F (A+B)+Cheeger.energy F (A-B)=
      2 * Cheeger.energy F A + 2 * Cheeger.energy F B := by
    simp only [Cheeger.energy,map_add,map_sub,conjTranspose_add,conjTranspose_sub,
      Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,trace_add,trace_sub,
      Complex.add_re,Complex.sub_re]
    ring
  have h := hp V (V-X)
  rw [sub_sub_cancel] at h
  linarith only [hv,hd,h,(energy_range hf hs (V+(V-X))).1,(energy_range hf hs (V-X)).2]

theorem energy_star (hf : Channel F) (X : Matrix n n ℂ) :
    Cheeger.energy F Xᴴ=Cheeger.energy F X := by
  have h := pairing_symm (F X) X
  unfold pairing at h
  rw [Cheeger.energy,Cheeger.energy,hf.map_star,conjTranspose_conjTranspose,
    Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,
    trace_mul_comm X Xᴴ,trace_mul_comm X (F X)ᴴ,h]

theorem trace_pair_sq (X Y : Matrix n n ℂ) :
    ‖(Xᴴ*Y).trace‖^2 ≤ ‖X‖^2 * ‖Y‖^2 := by
  by_cases h : (Xᴴ*Y).trace=0
  · rw [h,norm_zero,sq,zero_mul]; positivity
  have hp := pairing_bound ((Xᴴ*Y).trace • X) Y
  rw [pairing,conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.star_def,
    mul_comm (starRingEnd ℂ _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    norm_smul] at hp
  have hh := pow_le_pow_left₀ (sq_nonneg _) hp 2
  apply (mul_le_mul_iff_of_pos_left (pow_pos (norm_pos_iff.mpr h) 2)).mp
  linarith only [hh]

end LinearTest.Internal.Improvement
