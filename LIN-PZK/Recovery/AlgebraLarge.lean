import Recovery.AlgebraZero

/-! # The range of errors away from zero in ALT Proposition 3.5

The zero family already suffices when exp(-48) ≤ s < 1. This closes
the whole interval where the inverse logarithmic rate is defined,
including the exact s = 0 case by continuity of the rate. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I]

theorem large_rate {s : ℝ} (hs : Real.exp (-48) ≤ s) (hu : s < 1) :
    1 ≤ 3 / Real.sqrt (Real.log (1/s)/48) := by
  have hp := (Real.exp_pos _).trans_le hs
  have hl : 0 < Real.log (1/s) := Real.log_pos ((one_lt_div hp).mpr hu)
  have ht : Real.log (1/s) ≤ 48 := by
    have h := Real.log_le_log (Real.exp_pos _) hs
    rw [Real.log_exp] at h
    rw [one_div,Real.log_inv]
    linarith only [h]
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt (Real.log (1/s)/48)),one_mul]
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [ht]⟩)

theorem zero_family (q : I → Matrix n n ℂ) :
    Orthogonalizes q (fun _ => 0) := by
  constructor
  · intro i
    simpa [initialProj] using (Projection.zero (n:=n))
  · intro i
    simpa using (Projection.zero (n:=n))
  · intro i
    simp
  · intro i j _
    simp [initialProj]
  · simpa [initialProj] using (Projection.zero (n:=n))

theorem orthogonalize_any [DecidableEq I] {q : I → Matrix n n ℂ}
    (hq : ∀ i, Projection (q i)) (hsize : (∑ i, (q i).trace.re) ≤ 3 * Fintype.card n)
    (u : J → unitaryGroup n ℂ) {s : ℝ} (hs : totalDefect u q ≤ s)
    (hu : s < 1) :
    ∃ V : I → Matrix n n ℂ, Orthogonalizes q V ∧
      (1-∑ i, initialProj V i).trace.re ≤ deficiency (positive_sum hq) +
        3 / Real.sqrt (Real.log (1/s)/48) * Fintype.card n ∧
      totalDefect u V ≤ 108 / Real.sqrt (Real.log (1/s)/48) ∧
      totalDefect u (initialProj V) ≤ 432 / Real.sqrt (Real.log (1/s)/48) := by
  rcases le_total s (Real.exp (-48)) with hh|hh
  · exact orthogonalize_full hq hsize u hs hh
  refine ⟨fun _ => 0,zero_family q,?_,?_,?_⟩
  · simp only [initialProj,conjTranspose_zero,Matrix.zero_mul,sum_const_zero,
      sub_zero,trace_one,Complex.natCast_re]
    refine le_add_of_nonneg_of_le ?_ (le_mul_of_one_le_left (Nat.cast_nonneg _) (large_rate hh hu))
    exact sum_nonneg fun _ _ => sq_nonneg _
  · simp only [totalDefect,defect,Matrix.mul_zero,Matrix.zero_mul,sub_self,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,zero_div]
    positivity
  · simp only [initialProj,totalDefect,defect,conjTranspose_zero,Matrix.mul_zero,
      Matrix.zero_mul,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,zero_div]
    positivity

end LinearTest.Internal.Improvement
