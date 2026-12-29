import Recovery.AlgebraTransport

/-! # Partial polar isometries for products of projections -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {P Q T : Matrix n n ℂ}

theorem diag_mul (U : unitaryGroup n ℂ) (x y : n → ℝ) :
    diagOp U x * diagOp U y = diagOp U (fun i => x i * y i) := by
  rw [diagOp,diagOp,diagOp,spectral_mul]
  simp only [Complex.ofReal_mul]

theorem diag_trace (U : unitaryGroup n ℂ) (x : n → ℝ) :
    (diagOp U x).trace.re = ∑ i, x i := by
  rw [diagOp,spectral_trace,Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem partial_root (ht : T.PosSemidef) (hu : (1-T).PosSemidef) :
    ∃ H : Matrix n n ℂ, Hᴴ=H ∧ Projection (H*T*H) ∧
      T.trace.re ≤ (T*H).trace.re ∧ ∃ K, K*T=H := by
  let U := ht.isHermitian.eigenvectorUnitary
  let t := ht.isHermitian.eigenvalues
  have he : T=diagOp U t := ht.isHermitian.spectral_theorem
  have hn : ∀ i, 0 ≤ t i := ht.eigenvalues_nonneg
  have hm := spectral_unit_interval U t (he ▸ hu)
  let f := fun i => (Real.sqrt (t i))⁻¹
  have hp : (diagOp U f).PosSemidef := diag_pos U fun i => inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨diagOp U f,hp.isHermitian.eq,?_,?_,diagOp U (fun i => f i / t i),?_⟩
  · have hx : diagOp U f * T * diagOp U f = cutProj U (supp t) := by
      rw [he,diag_mul,diag_mul,diag_cut]
      apply congrArg (diagOp U)
      funext i
      by_cases hz : t i = 0
      · simp [f,ind,supp,hz]
      · simp only [f,ind,supp,mem_filter,mem_univ,true_and,if_pos hz]
        have hv : Real.sqrt (t i) ≠ 0 := (Real.sqrt_pos.mpr ((hn i).lt_of_ne (Ne.symm hz))).ne'
        field_simp
    rw [hx]
    exact cut_projection U _
  · rw [he,diag_mul,diag_trace,diag_trace]
    refine sum_le_sum fun i _ => ?_
    by_cases hz : t i = 0
    · rw [hz,zero_mul]
    unfold f
    have hv : 0 < Real.sqrt (t i) := Real.sqrt_pos.mpr ((hn i).lt_of_ne (Ne.symm hz))
    rw [← div_eq_mul_inv,le_div_iff₀ hv]
    exact mul_le_of_le_one_right (hn i) (by nlinarith [Real.sq_sqrt (hn i),hm i])
  · rw [he,diag_mul]
    apply congrArg (diagOp U)
    funext i
    by_cases hz : t i = 0
    · simp [f,hz]
    · exact div_mul_cancel₀ _ hz

theorem partial_bridge (hp : Projection P) (hq : Projection Q) :
    ∃ W : Matrix n n ℂ, Projection (Wᴴ*W) ∧ W*P=W ∧ Q*W=W ∧
      (P*Q).trace.re ≤ W.trace.re := by
  have ht := hq.pos.mul_mul_conjTranspose_same P
  rw [hp.herm] at ht
  have hu : (1-P*Q*P).PosSemidef := by
    have h := (hq.sub Projection.one (Matrix.mul_one Q)).pos.mul_mul_conjTranspose_same P
    rw [hp.herm,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hp.square] at h
    simpa only [sub_add_sub_cancel] using
      (hp.sub Projection.one (Matrix.mul_one P)).pos.add h
  obtain ⟨H,hh,hpr,hl,K,hk⟩ := partial_root ht hu
  have hhp : H*P=H := by
    rw [← hk,Matrix.mul_assoc K,Matrix.mul_assoc (P*Q),hp.square]
  have hpH : P*H=H := by
    simpa only [conjTranspose_mul,hh,hp.herm] using congrArg conjTranspose hhp
  refine ⟨Q*H,?_,by rw [Matrix.mul_assoc,hhp],by rw [← Matrix.mul_assoc,hq.square],?_⟩
  · rw [conjTranspose_mul,hq.herm,hh,← Matrix.mul_assoc,Matrix.mul_assoc H Q Q,hq.square]
    rwa [← Matrix.mul_assoc H (P*Q),← Matrix.mul_assoc H P Q,hhp,Matrix.mul_assoc _ P H,hpH] at hpr
  · rwa [trace_mul_comm (P*Q) P,← Matrix.mul_assoc P P,hp.square,Matrix.mul_assoc (P*Q) P H,
      hpH,Matrix.mul_assoc P Q H,trace_mul_comm P (Q*H),Matrix.mul_assoc Q H P,hhp] at hl

end LinearTest.Internal.Improvement
