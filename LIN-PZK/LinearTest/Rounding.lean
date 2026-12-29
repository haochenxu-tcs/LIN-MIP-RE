import LinearTest.Schmidt
import LinearTest.HilbertSchmidt
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-!
# Spectral rounding of the common Schmidt cut in P Lemma 3.2

The inclusion V is rectangular. B is the compression Vᴴ Y V of a reflection
and C = YV − VB is its leakage. The sign at eigenvalue zero is +1.
All matrix norms in this file are unnormalized Frobenius norms.
-/

noncomputable section
namespace LinearTest.Rounding
open Matrix Finset
open scoped Matrix ComplexConjugate
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

def sgn (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem sign_bound {x : ℝ} (hx : 0 ≤ 1 - x*x) :
    (x - sgn x) * (x - sgn x) ≤ 1 - x*x := by
  have h : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  unfold sgn
  split <;> nlinarith [h.1, h.2]

omit [Fintype n] [DecidableEq n] in
private theorem gram_diag_nonneg (A : Matrix m n ℂ) (i : n) :
    0 ≤ ((Aᴴ * A) i i).re := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply sum_nonneg
  intro j _
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact sq_nonneg _

private def rd (f : n → ℝ) : Matrix n n ℂ := diagonal (fun i => (f i : ℂ))

omit [Fintype n] in
private theorem rd_symm (f : n → ℝ) : (rd f)ᴴ = rd f := by
  unfold rd
  rw [diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  change star (f i : ℂ) = (f i : ℂ)
  simp [Complex.star_def]

private theorem rd_prod (f g : n → ℝ) : rd f * rd g = rd (fun i => f i * g i) := by
  simp only [rd, diagonal_mul_diagonal, Complex.ofReal_mul]

omit [Fintype n] in
private theorem rd_sub (f g : n → ℝ) : rd f - rd g = rd (fun i => f i - g i) := by
  simp only [rd, diagonal_sub, Complex.ofReal_sub]

omit [Fintype n] in
private theorem rd_one : rd (fun _ : n => 1) = 1 := by simp [rd]

private theorem rd_sign (f : n → ℝ) :
    rd (fun i => sgn (f i)) * rd (fun i => sgn (f i)) = 1 := by
  rw [rd_prod, ← rd_one]
  apply congrArg rd
  funext i
  unfold sgn
  split <;> norm_num

private theorem rd_trace (f : n → ℝ) : (rd f).trace.re = ∑ i, f i := by
  simp [rd, trace_diagonal, Complex.re_sum]

/-- Spectral sign rounding for a Hermitian matrix B with factored defect CᴴC.
The conclusion gives an actual complex Hermitian involution. -/
theorem sign_rounding {B : Matrix n n ℂ} (hb : B.IsHermitian)
    (C : Matrix m n ℂ) (hc : Cᴴ * C = 1 - B * B) :
    ∃ U : Matrix n n ℂ, Uᴴ = U ∧ U * U = 1 ∧ ‖B - U‖^2 ≤ ‖C‖^2 := by
  let W := hb.eigenvectorUnitary
  let L := hb.eigenvalues
  let S := fun i => sgn (L i)
  have hw : W.valᴴ * W.val = 1 := W.property.1
  have hw' : W.val * W.valᴴ = 1 := W.property.2
  have hl : W.valᴴ * B * W.val = rd L := hb.star_mul_self_mul_eq_diagonal
  have hs : rd S * rd S = 1 := rd_sign L
  let U := W.val * rd S * W.valᴴ
  have hu : Uᴴ = U := by
    unfold U
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      rd_symm, Matrix.mul_assoc]
  have huu : U * U = 1 := by
    unfold U
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc W.valᴴ,
      ← Matrix.mul_assoc W.valᴴ, hw, Matrix.one_mul,
      ← Matrix.mul_assoc (rd S), hs, Matrix.one_mul, hw']
  have hdiag : (C * W.val)ᴴ * (C * W.val) = rd (fun i => 1 - L i * L i) := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Cᴴ, hc,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hw]
    have he : W.valᴴ * (B * B) * W.val = rd L * rd L := by
      rw [← hl, Matrix.mul_assoc (W.valᴴ * B), ← Matrix.mul_assoc W.val,
        ← Matrix.mul_assoc W.val, hw', Matrix.one_mul, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    rw [he, rd_prod, ← rd_one, rd_sub]
  have hn (i : n) : 0 ≤ 1 - L i * L i := by
    have h := gram_diag_nonneg (C * W.val) i
    rw [hdiag, rd, diagonal_apply_eq, Complex.ofReal_re] at h
    exact h
  have hd : W.valᴴ * (B - U) * W.val = rd (fun i => L i - S i) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hl]
    unfold U
    rw [← Matrix.mul_assoc W.valᴴ, ← Matrix.mul_assoc W.valᴴ, hw, Matrix.one_mul,
      Matrix.mul_assoc, hw, Matrix.mul_one, rd_sub]
  refine ⟨U, hu, huu, ?_⟩
  have hwi : W.valᴴᴴ * W.valᴴ = 1 := by rw [conjTranspose_conjTranspose, hw']
  rw [← HS.isometry hwi (B - U), ← HS.right W (W.valᴴ * (B-U)),
    hd, ← HS.right W C, HS.sq_trace, HS.sq_trace, rd_symm, rd_prod, hdiag,
    rd_trace, rd_trace]
  exact sum_le_sum fun i _ => sign_bound (hn i)


variable [DecidableEq m]

omit [DecidableEq m] [DecidableEq n] in
private theorem pythagoras {A B : Matrix m n ℂ} (h : Aᴴ * B = 0) :
    ‖A + B‖^2 = ‖A‖^2 + ‖B‖^2 := by
  have ht := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at ht
  rw [HS.sq_trace, HS.sq_trace, HS.sq_trace, conjTranspose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, h, ht, add_zero, zero_add, trace_add, Complex.add_re]

omit [DecidableEq m] in
private theorem left_isometry {V : Matrix m n ℂ} (hv : Vᴴ * V = 1)
    (A : Matrix n m ℂ) : ‖V * A‖^2 = ‖A‖^2 := by
  rw [HS.sq_trace, HS.sq_trace, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul]

/-- Rounding a compression to a reflection gives a rectangular intertwiner.
The estimate has no rank or dimension factor. -/
theorem compress {Y : Matrix m m ℂ} (hy : Yᴴ = Y) (hy2 : Y * Y = 1)
    {V : Matrix m n ℂ} (hv : Vᴴ * V = 1) :
    ∃ U : Matrix n n ℂ, Uᴴ = U ∧ U * U = 1 ∧
      ‖Y * V - V * U‖^2 ≤ ‖Y * (V * Vᴴ) - (V * Vᴴ) * Y‖^2 := by
  let B := Vᴴ * Y * V
  let C := Y * V - V * B
  have hb : Bᴴ = B := by
    unfold B
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hy,
      Matrix.mul_assoc]
  have ho : Cᴴ * V = 0 := by
    unfold C
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hy, hb,
      Matrix.sub_mul, Matrix.mul_assoc B, hv, Matrix.mul_one]
    exact sub_self _
  have hc : Cᴴ * C = 1 - B * B := by
    calc
      _ = Cᴴ * (Y * V) - Cᴴ * (V * B) := Matrix.mul_sub _ _ _
      _ = Cᴴ * (Y * V) := by rw [← Matrix.mul_assoc Cᴴ V, ho, Matrix.zero_mul, sub_zero]
      _ = _ := by
        unfold C
        rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hy, hb,
          Matrix.sub_mul, Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Y, hy2,
          Matrix.one_mul, hv, Matrix.mul_assoc B, ← Matrix.mul_assoc Vᴴ]
  obtain ⟨U, hus, huu, he⟩ := sign_rounding (B := B) hb C hc
  refine ⟨U, hus, huu, ?_⟩
  have hL : ‖Y * V - V * U‖^2 = ‖C‖^2 + ‖B - U‖^2 := by
    have hform : Y * V - V * U = C + V * (B - U) := by
      unfold C
      rw [Matrix.mul_sub]
      abel
    have hz : Cᴴ * (V * (B - U)) = 0 := by
      rw [← Matrix.mul_assoc, ho, Matrix.zero_mul]
    rw [hform, pythagoras hz, HS.isometry hv]
  have hR : ‖Y * (V * Vᴴ) - (V * Vᴴ) * Y‖^2 = ‖C‖^2 + ‖C‖^2 := by
    have hform : Y * (V * Vᴴ) - (V * Vᴴ) * Y = C * Vᴴ + -(V * Cᴴ) := by
      unfold C
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hy, hb,
        Matrix.sub_mul, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
      abel
    have hz : (C * Vᴴ)ᴴ * -(V * Cᴴ) = 0 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.mul_assoc,
        ← Matrix.mul_assoc Cᴴ, ho, Matrix.zero_mul, Matrix.mul_zero, neg_zero]
    have hcv : ‖C * Vᴴ‖ = ‖V * Cᴴ‖ := by
      rw [← Matrix.frobenius_norm_conjTranspose (C * Vᴴ), conjTranspose_mul,
        conjTranspose_conjTranspose]
    rw [hform, pythagoras hz, norm_neg, hcv, left_isometry hv, Matrix.frobenius_norm_conjTranspose]
  rw [hL, hR]
  exact add_le_add le_rfl he


open Schmidt

/-- Canonical inclusion of the coordinate subspace selected by p. -/
def incl (p : m → Prop) : Matrix m (Subtype p) ℂ :=
  Matrix.of fun i j => if i = j.val then 1 else 0

omit [Fintype n] [DecidableEq n] in
theorem incl_mul (p : m → Prop) (A : Matrix n m ℂ) (i : n) (j : Subtype p) :
    (A * incl p) i j = A i j.val := by
  simp [Matrix.mul_apply, incl]

theorem incl_isometry (p : m → Prop) [DecidablePred p] :
    (incl p)ᴴ * incl p = 1 := by
  ext i j
  rw [incl_mul, conjTranspose_apply]
  simp [incl, Matrix.one_apply, Subtype.val_inj, eq_comm]

theorem incl_projection (p : m → Prop) [DecidablePred p] :
    incl p * (incl p)ᴴ = diagonal (fun i => if p i then 1 else 0) := by
  ext i j
  by_cases hi : p i
  · let x : Subtype p := ⟨i, hi⟩
    rw [Matrix.mul_apply, sum_eq_single x]
    · simp [incl, x, hi, diagonal_apply, eq_comm]
    · intro y _ hy
      have hyi : i ≠ y.val := fun e => hy (Subtype.ext e.symm)
      simp [incl, hyi]
    · simp
  · rw [Matrix.mul_apply]
    have hzero (k : Subtype p) : i ≠ k.val := fun e => hi (e.symm ▸ k.property)
    simp [incl, hzero, diagonal_apply, hi]

omit [DecidableEq m] in
theorem cut_rank (d : m → ℝ) (t : ℝ) :
    cutRank d t = (Fintype.card {i // t ≤ (d i)^2} : ℝ) := by
  simp [cutRank, bit, Fintype.card_subtype, ← sum_filter]

theorem cut_diff (d : m → ℝ) (t : ℝ) (A Y : Matrix m m ℂ) :
    ‖(A-Y) * incl (fun i => t ≤ (d i)^2)‖^2 = cutDiff d A Y t := by
  rw [HS.sq_entries]
  apply sum_congr rfl
  intro i _
  let p := fun j => t ≤ (d j)^2
  have h : ∀ j, j ∈ univ.filter p ↔ p j := fun j => by simp
  simp only [incl_mul, Matrix.sub_apply]
  rw [← sum_subtype _ h (fun j => ‖A i j - Y i j‖^2), sum_filter]
  apply sum_congr rfl
  intro j _
  unfold bit
  split <;> simp

theorem cut_comm (d : m → ℝ) (t : ℝ) (Y : Matrix m m ℂ) :
    let V := incl (fun i => t ≤ (d i)^2)
    ‖Y * (V * Vᴴ) - (V * Vᴴ) * Y‖^2 = cutComm d Y t := by
  dsimp only
  rw [incl_projection, HS.sq_entries]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold bit
  by_cases hi : t ≤ (d i)^2 <;> by_cases hj : t ≤ (d j)^2 <;>
    simp [hi, hj]


omit [Fintype m] [DecidableEq m] in
private theorem herm_entries {A : Matrix m m ℂ} (h : Aᴴ = A)
    (i j : m) : A j i = conj (A i j) := by
  have he := congrArg (fun M : Matrix m m ℂ => M j i) h
  simpa only [conjTranspose_apply, Complex.star_def] using he.symm

theorem reflection_row_norm {Y : Matrix m m ℂ} (hy : Yᴴ = Y)
    (hy2 : Y * Y = 1) (i : m) : ∑ j, ‖Y i j‖^2 = 1 := by
  have h : (Y * Yᴴ) i i = 1 := by rw [hy, hy2, Matrix.one_apply_eq]
  have he := congrArg Complex.re h
  simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re] using he

omit [DecidableEq m] [DecidableEq n] in
private theorem split_error (A B : Matrix m n ℂ) :
    ‖A + B‖^2 ≤ 2 * (‖A‖^2 + ‖B‖^2) := by
  have he : ‖A + B‖^2 ≤ (‖A‖ + ‖B‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖A‖ - ‖B‖)]

/-- Express the Schmidt input bound directly in Frobenius notation. -/
theorem err_matrix (d : m → ℝ) (A Y : Matrix m m ℂ) :
    err d A Y = ‖A * diagonal (fun i => (d i : ℂ)) -
      diagonal (fun i => (d i : ℂ)) * Y‖^2 := by
  rw [HS.sq_entries]
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, err, entry]

/-- K indexes incidences and J indexes variable names. A single cut works
for all incidences and one rounded reflection is chosen per variable name,
even if that name occurs in many different rows. -/
theorem common_reflections {K J : Type*} [Fintype K] (port : K → J)
    {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) (hn : ∑ i, (d i)^2 = 1)
    {A : K → Matrix m m ℂ} {Y : J → Matrix m m ℂ}
    (hA : ∀ k, (A k)ᴴ = A k)
    (hY : ∀ j, (Y j)ᴴ = Y j) (hu : ∀ j, Y j * Y j = 1)
    {μ : K → ℝ} (hμ : ∀ k, 0 ≤ μ k) (ht : ∑ k, μ k = 1)
    {E : ℝ} (hE : (∑ k, μ k * ‖A k * diagonal (fun i => (d i : ℂ)) -
      diagonal (fun i => (d i : ℂ)) * Y (port k)‖^2) ≤ E) :
    ∃ t ∈ spectrum d, 0 < t ∧ 0 < Fintype.card {i // t ≤ (d i)^2} ∧
      ∃ U : J → Matrix.unitaryGroup {i // t ≤ (d i)^2} ℂ,
        (∀ j, U j * U j = 1) ∧
        let V := incl (fun i => t ≤ (d i)^2)
        Vᴴ * V = 1 ∧
        (∑ k, μ k * ‖A k * V - V * (U (port k)).val‖^2) ≤
          2 * (Fintype.card {i // t ≤ (d i)^2} : ℝ) * (2 * E + 2 * Real.sqrt (2 * E)) := by
  have he : (∑ k, μ k * err d (A k) (Y (port k))) ≤ E := by
    simp only [err_matrix]
    exact hE
  obtain ⟨t, ts, tp, hr, hb⟩ := common_cut hd hn
    (A := fun k => A k) (Y := fun k => Y (port k))
    (fun k => herm_entries (hA k)) (fun k => herm_entries (hY (port k)))
    (fun k => reflection_row_norm (hY (port k)) (hu (port k))) hμ ht he
  rw [cut_rank] at hr hb
  let p := fun i => t ≤ (d i)^2
  let V := incl p
  have hv : Vᴴ * V = 1 := incl_isometry p
  have hex (j : J) : ∃ U : Matrix.unitaryGroup (Subtype p) ℂ, U * U = 1 ∧
      ‖Y j * V - V * U.val‖^2 ≤ cutComm d (Y j) t := by
    obtain ⟨W, hw, hw2, hwc⟩ := compress (hY j) (hu j) hv
    have huW : W ∈ Matrix.unitaryGroup (Subtype p) ℂ := by
      change Wᴴ * W = 1 ∧ W * Wᴴ = 1
      rw [hw, hw2]
      exact ⟨rfl, rfl⟩
    exact ⟨⟨W, huW⟩, Subtype.ext hw2, hwc.trans_eq (cut_comm d t (Y j))⟩
  choose U huU heU using hex
  refine ⟨t, ts, tp, ?_, U, huU, hv, ?_⟩
  · exact_mod_cast hr
  · have hl (k : K) : ‖A k * V - V * (U (port k)).val‖^2 ≤
        2 * (cutDiff d (A k) (Y (port k)) t + cutComm d (Y (port k)) t) := by
      have hform : A k * V - V * (U (port k)).val =
          (A k - Y (port k)) * V + (Y (port k) * V - V * (U (port k)).val) := by
        rw [Matrix.sub_mul]
        abel
      rw [hform]
      refine (split_error _ _).trans ?_
      exact mul_le_mul_of_nonneg_left
        (add_le_add (cut_diff d t (A k) (Y (port k))).le (heU (port k))) (by norm_num)
    apply le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hl k) (hμ k))
    simp only [mul_left_comm (μ _) (2 : ℝ), ← mul_sum]
    rw [mul_assoc 2]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)

end LinearTest.Rounding
