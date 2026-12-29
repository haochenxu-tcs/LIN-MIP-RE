import Recovery.AlgebraBridge

/-! # Compressing a projection into a prescribed corner

For the third step of ALT Theorem 4.3 the range projection of BP
serves in place of the spectral cutoff of BPB. It cannot increase rank.
All traces and boundary terms in this file are unnormalized.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


theorem range_compress (hb : Projection B) (hp : Projection P) :
    ∃ R : Matrix n n ℂ, Projection R ∧ B*R=R ∧ R.rank ≤ P.rank ∧
    P.trace.re - ((1-B)*P).trace.re ≤ R.trace.re ∧
    ‖R-P‖^2 ≤ 2 * ((1-B)*P).trace.re := by
  obtain ⟨R,hr,hi,Z,hz⟩ := range_projection (B*P)
  have h : B*R=R := by rw [← hz,← Matrix.mul_assoc,← Matrix.mul_assoc,hb.square]
  have h' : R*B=R := by
    simpa only [conjTranspose_mul,hb.herm,hr.herm] using congrArg conjTranspose h
  have ht : R*P=B*P := by rw [← Matrix.mul_assoc,h'] at hi;exact hi
  have hk : R.rank ≤ P.rank := by
    rw [← hz]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨R,hr,h,hk,?_,?_⟩
  · rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,sub_sub_cancel,
      ← ht,trace_mul_comm]
    exact hp.overlap_le hr
  · have htr : R.trace.re ≤ P.trace.re := by
      rw [hr.trace_rank,hp.trace_rank]
      exact_mod_cast hk
    rw [hr.distance hp,ht,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]
    linarith only [htr]

theorem boundary_perturb (u : J → unitaryGroup n ℂ) (P R : Matrix n n ℂ) :
    boundary u R ≤ 2 * boundary u P + 2 * ‖R-P‖^2 := by
  have he (v : unitaryGroup n ℂ) :
      ‖v.val * R - R * v.val‖^2 ≤
        2 * ‖v.val * P - P * v.val‖^2 + 8 * ‖R-P‖^2 := by
    have h0 : v.val*R-R*v.val =
        v.val*P-P*v.val + (v.val*(R-P)-(R-P)*v.val) := by
      rw [Matrix.mul_sub,Matrix.sub_mul]
      abel
    have h1 := (norm_add_le (v.val*P-P*v.val) _).trans
      (add_le_add le_rfl (norm_sub_le (v.val*(R-P)) ((R-P)*v.val)))
    rw [← h0,HS.left,HS.right] at h1
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2,
      sq_nonneg (‖v.val*P-P*v.val‖-2*‖R-P‖)]
  have hu := sum_le_sum (s:=univ) (fun j _ => he (u j))
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at hu
  rw [boundary_raw,boundary_raw,raw,raw]
  have hj : 0 < (Fintype.card J : ℝ) := by positivity
  field_simp
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hu]

/-- Transfer of lower bounds from a low-eigenvalue corner.
The two ranks can differ. No positive lower bound on the trace is needed. -/
theorem boundary_from_corner (u : J → unitaryGroup n ℂ) {a : ℝ} {r : ℕ}
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : Projection B) (hp : Projection P) (hr : 2*P.rank ≤ r)
    (hmin : ∀ X, Projection X → B*X=X → 2*X.rank ≤ r →
      a * X.trace.re ≤ boundary u X) :
    a * P.trace.re ≤ 2 * boundary u P + 5 * ((1-B)*P).trace.re := by
  obtain ⟨X,hx,hbX,hk,ht,hd⟩ := range_compress hb hp
  have he := hmin X hx hbX (le_trans (Nat.mul_le_mul_left _ hk) hr)
  have hne := tr_prod_pos (hb.sub Projection.one (Matrix.mul_one _)).pos hp.pos
  linarith only [he,hd,boundary_perturb u P X,mul_le_mul_of_nonneg_left ht ha,
    mul_le_mul_of_nonneg_right ha' hne]

end LinearTest.Internal.Improvement
