import Recovery.AlgebraBridge
import Recovery.AlgebraTilt

/-! Compression to the large corner by the range of RP.
No partial isometry or assumption that P ≤ R is needed. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

theorem rank_boundary_bound (u : J → unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    boundary u X ≤ ‖X‖^2 := by
  rw [boundary_raw,raw]
  have h : (∑ j, ‖(u j).val*X-X*(u j).val‖^2) ≤ ∑ _ : J, 4*‖X‖^2 := by
    apply sum_le_sum
    intro j _
    have h := norm_sub_le ((u j).val*X) (X*(u j).val)
    rw [HS.left,HS.right] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem rank_boundary_sub (u : J → unitaryGroup n ℂ) (X Y : Matrix n n ℂ) :
    boundary u Y ≤ 2 * boundary u X + 2 * ‖X-Y‖^2 := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (rank_boundary_bound u (X-Y)) (by norm_num : (0:ℝ) ≤ 2)))
  simp only [boundary_raw,raw,← mul_div_assoc,← add_div,Finset.mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  let A := (u j).val*X-X*(u j).val
  let D := (u j).val*(X-Y)-(X-Y)*(u j).val
  have e : (u j).val*Y-Y*(u j).val = A-D := by
    unfold A D
    rw [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [e]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A D) 2).trans (by
    change (‖A‖+‖D‖)^2 ≤ 2*‖A‖^2 + 2*‖D‖^2
    linarith only [sq_nonneg (‖A‖-‖D‖)])

theorem low_compress (hs : S.PosSemidef) (t : ℝ) (hp : Projection P)
    (h : lowProjection hs t * P = P) :
    (S*P).trace.re ≤ t * P.trace.re := by
  let U := hs.isHermitian.eigenvectorUnitary
  let x := hs.isHermitian.eigenvalues
  let E := univ.filter fun i => x i ≤ t
  let L := lowProjection hs t
  have he : S = diagOp U x := hs.isHermitian.spectral_theorem
  have hu : (t • L - S * L).PosSemidef := by
    change (t • cutProj U E - S * cutProj U E).PosSemidef
    rw [he,diag_cut,diag_smul,diag_mul,diag_sub]
    apply diag_pos
    intro i
    by_cases hi : x i ≤ t
    · simp [E,ind,hi]
    · simp [E,ind,hi]
  have ht := tr_prod_pos hu hp.pos
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,show L*P=P from h,
    trace_sub,Complex.sub_re,trace_smul,Complex.smul_re,smul_eq_mul] at ht
  exact sub_nonneg.mp ht

theorem rank_compress (hs : S.PosSemidef) (hr : Projection R)
    (hsr : (S-(1-R)).PosSemidef) (hp : Projection P)
    (hbp : lowProjection hs (κ/512) * P=P) :
    ∃ Q, Projection Q ∧ Q*R=Q ∧ Q.trace.re ≤ P.trace.re ∧
      P.trace.re - κ/512*P.trace.re ≤ Q.trace.re ∧
      ‖P-Q‖^2 ≤ κ/256*P.trace.re := by
  obtain ⟨Q,hq,he,Z,hz⟩ := range_projection (R*P)
  have hqr : Q*R=Q := by
    have hh : R*Q=Q := by rw [← hz,← Matrix.mul_assoc,← Matrix.mul_assoc,hr.square]
    simpa only [conjTranspose_mul,hr.herm,hq.herm] using congrArg conjTranspose hh
  have hl : Q.trace.re ≤ P.trace.re := by
    rw [hq.trace_rank,hp.trace_rank]
    exact_mod_cast ((congrArg Matrix.rank hz.symm).le.trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))
  have hqp : Q*P=R*P := by rw [← he,← Matrix.mul_assoc,hqr]
  have ht := tr_prod_pos hsr hp.pos
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,trace_sub,trace_sub,
    Complex.sub_re,Complex.sub_re] at ht
  have hu := low_compress hs _ hp hbp
  have hn := hp.overlap_le hq
  rw [trace_mul_comm,hqp] at hn
  refine ⟨Q,hq,hqr,hl,by linarith only [hu,ht,hn],?_⟩
  rw [hp.distance hq,trace_mul_comm,hqp]
  linarith only [hu,ht,hl]

end LinearTest.Internal.Improvement
