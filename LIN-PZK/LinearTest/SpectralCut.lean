import LinearTest.Rounding

/-!
# Spectral correction in the Frobenius norm (P G.1)

An arbitrary Hermitian matrix is rounded at 1/2. In its eigenbasis the
squared distance to an orthogonal projection is affine in each diagonal
entry of the projection. This proves the nearest-projection bound,
including ties, and gives a concrete isometry onto the resulting subspace.
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Finset
open scoped Matrix ComplexConjugate
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
private theorem proj_gram {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) :
    (V * Vᴴ)ᴴ * (V * Vᴴ) = V * Vᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]

omit [DecidableEq m] in
private theorem gram_pos (B : Matrix m m ℂ) (i : m) :
    0 ≤ ((Bᴴ * B) i i).re := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact sq_nonneg _

private theorem proj_bounds {B : Matrix m m ℂ} (hB : Bᴴ * B = B) (i : m) :
    0 ≤ (B i i).re ∧ (B i i).re ≤ 1 := by
  have hB' : Bᴴ = B := by
    calc
      Bᴴ = (Bᴴ * B)ᴴ := (congrArg Matrix.conjTranspose hB).symm
      _ = B := by rw [conjTranspose_mul, conjTranspose_conjTranspose, hB]
  constructor
  · simpa only [hB] using gram_pos B i
  · have h := gram_pos (1 - B) i
    have he : (1 - B)ᴴ * (1 - B) = 1 - B := by
      rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub Bᴴ,
        hB, Matrix.mul_one, hB', sub_self, Matrix.one_mul, sub_zero]
    rw [he, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
    exact sub_nonneg.mp h

private def rd (f : m → ℝ) : Matrix m m ℂ := diagonal (fun i => (f i : ℂ))
private def cutoff (f : m → ℝ) : Matrix m m ℂ :=
  diagonal fun i => if 1/2 ≤ f i then 1 else 0

private theorem proj_error (f : m → ℝ) {B : Matrix m m ℂ} (hB : Bᴴ * B = B) (i : m) :
    (((rd f - B)ᴴ * (rd f - B)) i i).re =
      f i ^ 2 + (1 - 2 * f i) * (B i i).re := by
  have he : (rd f)ᴴ = rd f := by
    unfold rd
    rw [diagonal_conjTranspose]
    apply congrArg diagonal
    funext j
    change star (f j : ℂ) = (f j : ℂ)
    simp
  rw [conjTranspose_sub, he, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hB]
  simp only [rd, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    diagonal_apply_eq, conjTranspose_apply, Complex.star_def, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem cutoff_gram (f : m → ℝ) :
    (cutoff f)ᴴ * cutoff f = cutoff f := by
  unfold cutoff
  rw [← Rounding.incl_projection]
  exact proj_gram (Rounding.incl_isometry _)

private theorem cutoff_min (f : m → ℝ) {B : Matrix m m ℂ} (hB : Bᴴ * B = B) :
    ‖rd f - cutoff f‖ ^ 2 ≤ ‖rd f - B‖ ^ 2 := by
  rw [HS.sq_trace, HS.sq_trace]
  simp only [trace, diag_apply, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [proj_error f (cutoff_gram f), proj_error f hB, cutoff, diagonal_apply_eq]
  obtain ⟨h0,h1⟩ := proj_bounds hB i
  by_cases hi : 1 / 2 ≤ f i
  · rw [if_pos hi, Complex.one_re]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left h1 (by linarith))
  · rw [if_neg hi, Complex.zero_re]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 (by linarith))

private theorem cutoff_comm (f : m → ℝ) {A : Matrix m m ℂ}
    (ha : A * rd f = rd f * A) : A * cutoff f = cutoff f * A := by
  ext i j
  rw [cutoff, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hij := congrArg (fun M : Matrix m m ℂ => M i j) ha
  change (A * rd f) i j = (rd f * A) i j at hij
  rw [rd, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  by_cases h : A i j = 0
  · rw [h, zero_mul, mul_zero]
  · have hji : f j = f i :=
      Complex.ofReal_injective (mul_left_cancel₀ h (hij.trans (mul_comm _ _)))
    rw [hji, mul_comm]

private def frame (T : unitaryGroup m ℂ) (A : Matrix m m ℂ) : Matrix m m ℂ :=
  T.valᴴ * A * T.val

private theorem frame_mul (T : unitaryGroup m ℂ) (A B : Matrix m m ℂ) :
    frame T (A * B) = frame T A * frame T B := by
  have ht : T.val * T.valᴴ = 1 := T.property.2
  unfold frame
  rw [Matrix.mul_assoc (T.valᴴ * A), ← Matrix.mul_assoc T.val,
    ← Matrix.mul_assoc T.val, ht, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

private theorem frame_norm (T : unitaryGroup m ℂ) (A B : Matrix m m ℂ) :
    ‖frame T A - frame T B‖ = ‖A - B‖ := by
  have ht : T.valᴴᴴ * T.valᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact T.property.2
  unfold frame
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, HS.right, HS.isometry ht]

private theorem frame_injective (T : unitaryGroup m ℂ) : Function.Injective (frame T) := by
  intro A B h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← frame_norm T, h, sub_self, norm_zero]))

private theorem frame_gram (T : unitaryGroup m ℂ) {B : Matrix m m ℂ} (hB : Bᴴ * B = B) :
    (frame T B)ᴴ * frame T B = frame T B := by
  have he : (frame T B)ᴴ = frame T Bᴴ := by
    unfold frame
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [he, ← frame_mul, hB]

private theorem lift_cut (T : unitaryGroup m ℂ) (f : m → ℝ) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (W : Matrix m d ℂ),
      Wᴴ * W = 1 ∧ frame T (W * Wᴴ) = cutoff f := by
  let p := fun i => 1/2 ≤ f i
  have ht : T.valᴴ * T.val = 1 := T.property.1
  refine ⟨Subtype p, inferInstance, inferInstance, T.val * Rounding.incl p, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T.valᴴ, ht,
      Matrix.one_mul, Rounding.incl_isometry]
  · unfold frame
    rw [conjTranspose_mul, ← Matrix.mul_assoc T.valᴴ, ← Matrix.mul_assoc T.valᴴ,
      ht, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, ht, Matrix.mul_one]
    exact Rounding.incl_projection p

/-- The cutoff projection commutes with every matrix commuting with Q.
No positivity, spectral-gap, or dimension assumptions are needed. -/
theorem spectral_cut {V : Matrix m n ℂ} (hV : Vᴴ * V = 1)
    {Q : Matrix m m ℂ} (hQ : Q.IsHermitian) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (W : Matrix m d ℂ),
      Wᴴ * W = 1 ∧
      (∀ U : Matrix m m ℂ, U * Q = Q * U → U * (W * Wᴴ) = (W * Wᴴ) * U) ∧
      ‖W * Wᴴ - V * Vᴴ‖ ^ 2 ≤ 4 * ‖Q - V * Vᴴ‖ ^ 2 := by
  let T := hQ.eigenvectorUnitary
  let f := hQ.eigenvalues
  have hd : frame T Q = rd f := hQ.star_mul_self_mul_eq_diagonal
  obtain ⟨d,fd,dd,W,hW,hp⟩ := lift_cut T f
  refine ⟨d,fd,dd,W,hW,?_,?_⟩
  · intro U hU
    apply frame_injective T
    rw [frame_mul, frame_mul, hp]
    apply cutoff_comm
    rw [← hd, ← frame_mul, ← frame_mul, hU]
  · have hm : ‖Q - W * Wᴴ‖ ≤ ‖Q - V * Vᴴ‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← frame_norm T, ← frame_norm T Q (V * Vᴴ), hd, hp]
      exact cutoff_min f (frame_gram T (proj_gram hV))
    have hb : ‖W * Wᴴ - V * Vᴴ‖ ≤ 2 * ‖Q - V * Vᴴ‖ := by
      rw [two_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ Q _).trans (add_le_add ?_ le_rfl)
      rw [norm_sub_rev]
      exact hm
    calc
      _ ≤ (2 * ‖Q - V * Vᴴ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := by rw [mul_pow]; norm_num

end LinearTest.Correction
