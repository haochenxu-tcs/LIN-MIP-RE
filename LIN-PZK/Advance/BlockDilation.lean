import Advance.BlockExpand

/-! # Two-unitary midpoint realization of a contraction

The range projection of a Hermitian root identifies the polar
partial isometry. Equal-rank complements then give the full unitary.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


theorem extend_partial_unitary {W : Matrix n n ℂ} (hw : Projection (Wᴴ*W)) :
    ∃ U : unitaryGroup n ℂ, U.val * (Wᴴ*W) = W := by
  have hp := hw.sub Projection.one (Matrix.mul_one _)
  have hq := (range_proj hw).sub Projection.one (Matrix.mul_one _)
  have hr : (1-Wᴴ*W).rank = (1-W*Wᴴ).rank := by
    apply Nat.cast_injective (R:=ℝ)
    rw [← hp.trace_rank,← hq.trace_rank,trace_sub,trace_sub,trace_mul_comm W]
  obtain ⟨X,hx,hy⟩ := transport hp hq hr
  have hx' : Projection (Xᴴ*X) := hx.symm ▸ hp
  have hs : X * (Wᴴ*W) = 0 := by
    have h := partial_eq hx'
    rw [hx,Matrix.mul_sub,Matrix.mul_one] at h
    exact sub_eq_self.mp h
  have ht : Wᴴ * X = 0 := by
    have h := partial_right hx'
    rw [hy,Matrix.sub_mul,Matrix.one_mul] at h
    have hz := sub_eq_self.mp h
    apply gram_zero
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc W,hz,Matrix.mul_zero]
  have hu : Xᴴ * W = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg conjTranspose ht
  have hm : W+X ∈ unitaryGroup n ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    change (W+X)ᴴ * (W+X) = 1
    rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,ht,hu,hx]
    abel
  exact ⟨⟨W+X,hm⟩,by change (W+X)*(Wᴴ*W)=W;rw [Matrix.add_mul,partial_eq hw,hs,add_zero]⟩

theorem polar_root (hr : Rᴴ=R) (he : R*R=Bᴴ*B) :
    ∃ U : unitaryGroup n ℂ, U.val * R = B := by
  obtain ⟨P,hp,hpR,K,hK⟩ := range_projection R
  have hw : (B*K)ᴴ * (B*K) = P := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ,← he,Matrix.mul_assoc R,
      ← Matrix.mul_assoc,show Kᴴ*R=(R*K)ᴴ by rw [conjTranspose_mul,hr],hK,hp.herm,hp.square]
  obtain ⟨U,hu⟩ := extend_partial_unitary (W:=B*K) (by rw [hw];exact hp)
  rw [hw] at hu
  refine ⟨U,?_⟩
  rw [← hpR,← Matrix.mul_assoc,hu,Matrix.mul_assoc]
  have hz : R*(K*R-1)=0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hK,hpR,sub_self]
  have h : B*(K*R-1)=0 := by
    apply gram_zero
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ,← he,Matrix.mul_assoc R,
      hz,Matrix.mul_zero,Matrix.mul_zero]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h
  exact h

theorem complex_unitary {K : Matrix n n ℂ} (hr : Rᴴ=R) (hk : Kᴴ=K)
    (hc : R*K=K*R) (he : R*R+K*K=1) :
    R + Complex.I • K ∈ unitaryGroup n ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  change (R + Complex.I • K)ᴴ * (R + Complex.I • K) = 1
  rw [conjTranspose_add,conjTranspose_smul,hr,hk,Complex.star_def,Complex.conj_I,
    neg_smul,← sub_eq_add_neg,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.I_mul_I,neg_smul,one_smul,hc,← he]
  abel

theorem two_unitaries (h : (1-Bᴴ*B).PosSemidef) :
    ∃ U V : unitaryGroup n ℂ, U.val + V.val = B + B := by
  have ht := posSemidef_conjTranspose_mul_self B
  let W := ht.isHermitian.eigenvectorUnitary
  let t := ht.isHermitian.eigenvalues
  have he : Bᴴ*B=diagOp W t := ht.isHermitian.spectral_theorem
  have hn : ∀ i, 0 ≤ t i := ht.eigenvalues_nonneg
  have hm := spectral_unit_interval W t (he ▸ h)
  let R := diagOp W (fun i => Real.sqrt (t i))
  let K := diagOp W (fun i => Real.sqrt (1-t i))
  have hr : Rᴴ=R := (diag_pos W (fun i => Real.sqrt_nonneg (t i))).isHermitian.eq
  have hk : Kᴴ=K := (diag_pos W (fun i => Real.sqrt_nonneg (1-t i))).isHermitian.eq
  have hc : R*K=K*R := by
    unfold R K
    rw [diag_mul,diag_mul]
    exact congrArg (diagOp W) (funext fun i => mul_comm _ _)
  have hs : R*R=Bᴴ*B := by
    unfold R
    rw [diag_mul,he]
    exact congrArg (diagOp W) (funext fun i => Real.mul_self_sqrt (hn i))
  have hd : K*K=1-Bᴴ*B := by
    unfold K
    rw [diag_mul,he,← diag_one W,diag_sub]
    exact congrArg (diagOp W) (funext fun i => Real.mul_self_sqrt (sub_nonneg.mpr (hm i)))
  have hf : R*R+K*K=1 := by rw [hs,hd,add_sub_cancel]
  obtain ⟨U,hu⟩ := polar_root hr hs
  let A : unitaryGroup n ℂ := ⟨_,complex_unitary hr hk hc hf⟩
  refine ⟨U*A,U*A⁻¹,?_⟩
  change U.val * (R + Complex.I • K) + U.val * (R + Complex.I • K)ᴴ = B+B
  rw [conjTranspose_add,conjTranspose_smul,hr,hk,Complex.star_def,Complex.conj_I,
    neg_smul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_neg,hu]
  abel

end LinearTest.Internal.Improvement
