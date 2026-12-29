import Recovery.AlgebraThreshold
import Recovery.AlgebraFamily

/-! # The coverage defect and its dual trace bound

The shortfall from the identity is only measured on eigenvalues below
one. An arbitrary positive upper bound for the shortfall gives an upper
bound for this defect. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {X Y L : Matrix n n ℂ} {g : ℝ}

theorem diagonal_action (U : unitaryGroup n ℂ) (t : n → ℝ) (i : n) :
    atom U i * diagOp U t = (t i) • atom U i := by
  rw [atom,diag_cut,diag_smul]
  unfold diagOp
  rw [spectral_mul]
  apply congrArg (spectral U)
  funext j
  by_cases h : j = i <;> simp [ind,h]

theorem Projection.trace_rank (hp : Projection X) : X.trace.re = (X.rank : ℝ) := by
  let U := hp.pos.isHermitian.eigenvectorUnitary
  let t := hp.pos.isHermitian.eigenvalues
  have he : X = diagOp U t := hp.pos.isHermitian.spectral_theorem
  have ht (i : n) : t i = lit (t i) := by
    have h1 : atom U i * X = t i • atom U i := by rw [he,diagonal_action]
    have h2 := congrArg (fun Z => (atom U i * Z).trace.re) hp.square
    dsimp only at h2
    rw [← Matrix.mul_assoc,h1,Matrix.smul_mul,h1,trace_smul,trace_smul,atom_trace,
      Complex.smul_re,Complex.smul_re,Complex.one_re,smul_eq_mul,smul_eq_mul,mul_one] at h2
    by_cases h : t i = 0
    · simp [h,lit]
    · rw [lit,if_pos h]
      exact mul_left_cancel₀ h (h2.trans (mul_one _).symm)
  rw [he,diag_rank,diagOp,spectral_trace,Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact (sum_congr rfl fun i _ => ht i).trans (by simp only [lit,supp,← sum_filter,sum_const,nsmul_eq_mul,mul_one])

def deficiency (hY : Y.PosSemidef) : ℝ :=
  ∑ i, (max 0 (1 - Real.sqrt (hY.isHermitian.eigenvalues i))) ^ 2

theorem deficiency_le (hy : Y.PosSemidef) (hl : L.PosSemidef)
    (hb : (Y+L-1).PosSemidef) : deficiency hy ≤ L.trace.re := by
  let U := hy.isHermitian.eigenvectorUnitary
  let t := hy.isHermitian.eigenvalues
  have he : Y = diagOp U t := hy.isHermitian.spectral_theorem
  have hs : ∑ i, (atom U i * L).trace.re = L.trace.re := by
    rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,atom_all,Matrix.one_mul]
  rw [← hs]
  apply sum_le_sum
  intro i _
  have h1 := tr_prod_pos (atom_positive U i) hb
  rw [he,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,trace_sub,trace_add,atom_trace,
    Complex.sub_re,Complex.add_re,Complex.one_re,diag_entry] at h1
  have hn := tr_prod_pos (atom_positive U i) hl
  change (max 0 (1-Real.sqrt (t i)))^2 ≤ _
  rcases le_total (1 - Real.sqrt (t i)) 0 with h|h
  · rwa [max_eq_left h,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · rw [max_eq_right h]
    have ht : 0 ≤ t i := hy.eigenvalues_nonneg i
    linarith only [h1,Real.sq_sqrt ht,mul_nonneg (Real.sqrt_nonneg (t i)) h]

def lowCount (hx : X.PosSemidef) (g : ℝ) : ℕ :=
  (univ.filter fun i => hx.isHermitian.eigenvalues i ≤ g).card

theorem last_trace (hx : X.PosSemidef) (hg : 0 < g) :
    (g^2 • (g^2 • (1:Matrix n n ℂ) + X)⁻¹).trace.re ≤
      (lowCount hx g : ℝ) + g * Fintype.card n := by
  let U := hx.isHermitian.eigenvectorUnitary
  let t := hx.isHermitian.eigenvalues
  let A := g^2 • (1:Matrix n n ℂ) + X
  have he : X = diagOp U t := hx.isHermitian.spectral_theorem
  have ha : Lower (g^2) A := ⟨by positivity, by simpa [A] using hx⟩
  have hs : ∑ i, g^2 * (atom U i * A⁻¹).trace.re = (g^2 • A⁻¹).trace.re := by
    rw [← Finset.mul_sum,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,atom_all,Matrix.one_mul,
      trace_smul,Complex.smul_re,smul_eq_mul]
  have hu : ∑ i, ((if t i ≤ g then 1 else 0 : ℝ) + g) =
      (lowCount hx g : ℝ) + g * Fintype.card n := by
    rw [sum_add_distrib]
    simp [lowCount,t,← sum_filter,mul_comm]
  change (g^2 • A⁻¹).trace.re ≤ _
  rw [← hs,← hu]
  apply sum_le_sum
  intro i _
  have h0 := tr_prod_pos (atom_positive U i) ha.invpos
  have h1 : atom U i * A = g^2 • atom U i + t i • atom U i := by
    unfold A
    rw [he,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,diagonal_action]
  have h2 : g^2 * (atom U i * A⁻¹).trace.re + t i * (atom U i * A⁻¹).trace.re = 1 := by
    have h3 : (atom U i * A * A⁻¹).trace.re = 1 := by
      rw [Matrix.mul_assoc,ha.right,Matrix.mul_one,atom_trace,Complex.one_re]
    rwa [h1,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,
      trace_smul,trace_smul,Complex.add_re,Complex.smul_re,Complex.smul_re,
      smul_eq_mul,smul_eq_mul] at h3
  have ht : 0 ≤ t i := hx.eigenvalues_nonneg i
  split
  next h => linarith only [h2,mul_nonneg ht h0,hg]
  next h =>
    have h3 := mul_le_mul_of_nonneg_right (le_of_not_ge h) h0
    have h4 := mul_nonneg (sq_nonneg g) h0
    linarith only [mul_le_mul_of_nonneg_left
      (show g * (atom U i * A⁻¹).trace.re ≤ 1 by linarith only [h2,h3,h4]) hg.le]

end LinearTest.Internal.Improvement
