import Recovery.AlgebraOrthogonalize

/-! # Low spectral projections and ALT (4.11)

Control the overlap of a corrected range with the complement of the
corresponding low spectral corner, uniformly in the number of projections.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {X : Matrix n n ℂ} {t : ℝ}

def lowProjection (h : X.PosSemidef) (t : ℝ) :=
  cutProj h.isHermitian.eigenvectorUnitary
    (univ.filter fun i => h.isHermitian.eigenvalues i ≤ t)

theorem low_projection (h : X.PosSemidef) (t : ℝ) : Projection (lowProjection h t) :=
  cut_projection _ _

theorem low_trace (h : X.PosSemidef) (t : ℝ) :
    (lowProjection h t).trace.re = (lowCount h t : ℝ) := by
  rw [(low_projection h t).trace_rank,lowProjection,cut_rank]
  rfl

theorem low_square (h : X.PosSemidef) (ht : 0 ≤ t) :
    (X * X - t^2 • (1 - lowProjection h t)).PosSemidef := by
  let U := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  let S := univ.filter fun i => x i ≤ t
  have he : X = diagOp U x := h.isHermitian.spectral_theorem
  change (X*X-t^2 • (1-cutProj U S)).PosSemidef
  rw [he,diag_mul,diag_cut,← diag_one U,diag_sub,diag_smul,diag_sub]
  apply diag_pos
  intro i
  by_cases hi : x i ≤ t
  · simpa [ind,S,hi] using mul_self_nonneg (x i)
  · simpa [ind,S,hi,pow_two] using sub_nonneg.mpr
      (mul_self_le_mul_self ht (le_of_not_ge hi))

theorem low_overlap {A Q : I → Matrix n n ℂ} {b : ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hQ : ∀ i, Projection (Q i))
    (ht : 0 < t) (hb : (∑ i, (A i * A i * Q i).trace.re) ≤ b) :
    (∑ i, ((1-lowProjection (hA i) t) * Q i).trace.re) ≤ b / t^2 := by
  rw [le_div_iff₀' (pow_pos ht 2),Finset.mul_sum]
  refine le_trans (sum_le_sum fun i _ => ?_) hb
  have hx := tr_prod_pos (low_square (hA i) ht.le) (hQ i).pos
  rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,Complex.sub_re,
    trace_smul,Complex.smul_re,smul_eq_mul] at hx
  exact sub_nonneg.mp hx

variable {k : ℕ} {f : ℕ → Matrix n n ℂ}

theorem before_pos (hf : ∀ i < k+1, Projection (f i)) (i : Fin k) :
    (stack f (i.val+1)).PosSemidef :=
  stack_proj fun j hj => hf j (lt_trans hj (Nat.succ_lt_succ i.isLt))

theorem outside_low (hf : ∀ i < k+1, Projection (f i))
    {V : Fin k → Matrix n n ℂ} (hv : ∀ i, Projection (V i * (V i)ᴴ))
    {κ η : ℝ} (hk : 0 < κ)
    (hw : (∑ i : Fin k, (stack f (i.val+1) * stack f (i.val+1) *
      (V i * (V i)ᴴ)).trace.re) ≤ 3*η * Fintype.card n) :
    (∑ i : Fin k, ((1-lowProjection (before_pos hf i) (κ/512)) *
      (V i * (V i)ᴴ)).trace.re) ≤ 3*η * Fintype.card n / (κ/512)^2 :=
  low_overlap (A:=fun i : Fin k => stack f (i.val+1)) (Q:=fun i => V i * (V i)ᴴ)
    (before_pos hf) hv (by positivity) hw

end LinearTest.Internal.Improvement
