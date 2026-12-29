import LinearTest.HilbertSchmidt
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extending a correction to all sampling laws (P G.1)

The original unitaries act on the image of an isometry by conjugation
and on its orthogonal complement by the identity. A pointwise estimate
against the right uniform factor then gives a simultaneous bound for
every probability distribution on the left factor.
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Finset
open scoped BigOperators Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n d F : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
    [Fintype F] [Group F]

private def fill (T : Matrix d n ℂ) (B : Matrix n n ℂ) :=
  T * B * Tᴴ + (1 - T * Tᴴ)

private theorem fill_mul (T : Matrix d n ℂ) (hT : Tᴴ * T = 1)
    (B C : Matrix n n ℂ) : fill T (B * C) = fill T B * fill T C := by
  have he : (1 - T * Tᴴ) * T = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hT,Matrix.mul_one,sub_self]
  have hf : Tᴴ * (1 - T * Tᴴ) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hT,Matrix.one_mul,sub_self]
  have hg : (1 - T * Tᴴ) * (1 - T * Tᴴ) = 1 - T * Tᴴ := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,he,Matrix.zero_mul,sub_zero]
  have hh : T * B * Tᴴ * (T * C * Tᴴ) = T * (B * C) * Tᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (T*B),hT, Matrix.mul_one,
      Matrix.mul_assoc T B]
  unfold fill
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hh, hg, Matrix.mul_assoc _ Tᴴ, hf,
    ← Matrix.mul_assoc _ (T * C), ← Matrix.mul_assoc _ T C, he]
  simp only [Matrix.mul_zero, Matrix.zero_mul,add_zero,zero_add]

omit [DecidableEq n] [Fintype d] in
private theorem fill_star (T : Matrix d n ℂ) (B : Matrix n n ℂ) :
    (fill T B)ᴴ = fill T Bᴴ := by
  simp [fill,conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype d] in
private theorem fill_one (T : Matrix d n ℂ) : fill T 1 = 1 := by
  rw [fill,Matrix.mul_one,add_sub_cancel]

/-- Extension by the identity on the orthogonal complement of the range of T. -/
def pad (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) : unitaryGroup n ℂ →* unitaryGroup d ℂ where
  toFun V := by
    have hV : V.valᴴ * V.val = 1 := V.property.1
    have hu : (fill T V.val)ᴴ * fill T V.val = 1 := by
      rw [fill_star, ← fill_mul T hT, hV, fill_one]
    exact ⟨fill T V.val,hu,Matrix.mul_eq_one_comm.mp hu⟩
  map_one' := Subtype.ext (fill_one T)
  map_mul' V W := Subtype.ext (fill_mul T hT V.val W.val)

theorem pad_val (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) (V : unitaryGroup n ℂ) :
    (pad T hT V).val = T * V.val * Tᴴ + (1 - T * Tᴴ) := rfl

omit [DecidableEq d] in
private theorem iso_mul (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) (A : Matrix n d ℂ) :
    ‖T * A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), HS.sq_trace, HS.sq_trace,
    conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,hT,Matrix.one_mul]

theorem pad_norm (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) (V W : unitaryGroup n ℂ) :
    ‖(pad T hT V).val - (pad T hT W).val‖ = ‖V.val - W.val‖ := by
  rw [pad_val,pad_val,add_sub_add_right_eq_sub,← Matrix.sub_mul, ← Matrix.mul_sub,
    ← Matrix.frobenius_norm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    iso_mul T hT,Matrix.frobenius_norm_conjTranspose,HS.isometry hT]

def eta (U : F → unitaryGroup n ℂ) : ℝ :=
  (𝔼 h, 𝔼 k, ‖(U (h*k)).val - (U h).val * (U k).val‖^2) / Fintype.card n

def etaLaw (U : F → unitaryGroup n ℂ) (ν : F → ℝ) : ℝ :=
  (∑ h, ν h * (𝔼 k, ‖(U (h*k)).val - (U h).val * (U k).val‖^2)) / Fintype.card n

omit [DecidableEq d] in
private theorem chain (A B C D : Matrix d d ℂ) :
    ‖A - D‖^2 ≤ 3 * (‖A - B‖^2 + ‖B - C‖^2 + ‖C - D‖^2) := by
  have h : ‖A - D‖ ≤ ‖A - B‖ + ‖B - C‖ + ‖C - D‖ :=
    (norm_sub_le_norm_sub_add_norm_sub A C D).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub A B C) le_rfl)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  linarith only [sq_nonneg (‖A - B‖ - ‖B - C‖),sq_nonneg (‖B - C‖ - ‖C - D‖),
    sq_nonneg (‖A - B‖ - ‖C - D‖)]

omit [Fintype F] in
private theorem at_pair (U : F → unitaryGroup n ℂ) (ρ : F →* unitaryGroup d ℂ)
    (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) (h k : F) :
    ‖(ρ h).val - (pad T hT (U h)).val‖^2 ≤ 3 * (
      ‖(ρ k).val - (pad T hT (U k)).val‖^2 +
      ‖(ρ (h*k)).val - (pad T hT (U (h*k))).val‖^2 +
      ‖(U (h*k)).val - (U h).val * (U k).val‖^2) := by
  let W := pad T hT
  have h₁ : ‖(ρ h).val * (W (U k)).val - (ρ (h*k)).val‖ =
      ‖(ρ k).val - (W (U k)).val‖ := by
    rw [map_mul]
    change ‖(ρ h).val * (W (U k)).val - (ρ h).val * (ρ k).val‖ = _
    rw [← Matrix.mul_sub,HS.left,norm_sub_rev]
  have h₂ : ‖(W (U (h*k))).val - (W (U h)).val * (W (U k)).val‖ =
      ‖(U (h*k)).val - (U h).val * (U k).val‖ := by
    change ‖(W (U (h*k))).val - (W (U h) * W (U k)).val‖ = _
    rw [← map_mul]
    exact pad_norm T hT _ _
  rw [← HS.right (W (U k)) ((ρ h).val - (pad T hT (U h)).val),Matrix.sub_mul]
  have hp := chain ((ρ h).val * (W (U k)).val) (ρ (h*k)).val (W (U (h*k))).val
    ((W (U h)).val * (W (U k)).val)
  rw [h₁,h₂] at hp
  exact hp

theorem at_left (U : F → unitaryGroup n ℂ) (ρ : F →* unitaryGroup d ℂ)
    (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) (h : F) :
    ‖(ρ h).val - (pad T hT (U h)).val‖^2 ≤
      6 * (𝔼 k, ‖(ρ k).val - (pad T hT (U k)).val‖^2) +
      3 * (𝔼 k, ‖(U (h*k)).val - (U h).val * (U k).val‖^2) := by
  let e := fun k => ‖(ρ k).val - (pad T hT (U k)).val‖^2
  have hx : (𝔼 k, e (h*k)) = 𝔼 k, e k := Fintype.expect_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
  have hp := expect_le_expect (s := univ) (fun k _ => at_pair U ρ T hT h k)
  rw [Fintype.expect_const,← Finset.mul_expect,expect_add_distrib,expect_add_distrib] at hp
  unfold e at hx
  rw [hx] at hp
  linarith only [hp]

theorem weighted [Nonempty n] (U : F → unitaryGroup n ℂ) (ρ : F →* unitaryGroup d ℂ)
    (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) (hdim : Fintype.card n ≤ Fintype.card d)
    (H : (𝔼 h, ‖(ρ h).val - (pad T hT (U h)).val‖^2) ≤
      1024 * (𝔼 h, 𝔼 k, ‖(U (h*k)).val - (U h).val * (U k).val‖^2))
    (ν : F → ℝ) (hn : ∀ h, 0 ≤ ν h) (hs : ∑ h, ν h = 1) :
    (∑ h, ν h * HS.dist₂ (ρ h) (pad T hT (U h)) ^ 2) ≤
      6144 * eta U + 3 * etaLaw U ν := by
  let E := fun h => ‖(ρ h).val - (pad T hT (U h)).val‖^2
  let D := fun h => 𝔼 k, ‖(U (h*k)).val - (U h).val * (U k).val‖^2
  have hsum : (∑ h, ν h * E h) ≤ 6144 * (𝔼 h, D h) + 3 * (∑ h, ν h * D h) := by
    calc
      _ ≤ ∑ h, (ν h * (6144 * (𝔼 h, D h)) + 3 * (ν h * D h)) := by
        apply sum_le_sum
        intro h _
        rw [mul_left_comm (3:ℝ) (ν h), ← mul_add]
        apply mul_le_mul_of_nonneg_left _ (hn h)
        unfold E D
        linarith only [H,at_left U ρ T hT h]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hs,one_mul,← mul_sum]
  simp only [HS.dist₂,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_div_assoc,← sum_div]
  have hh : (0 : ℝ) ≤ ∑ h,ν h * E h := sum_nonneg fun h _ => mul_nonneg (hn h) (sq_nonneg _)
  have hn' : (0:ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  refine (div_le_div_of_nonneg_left hh hn' (Nat.cast_le.mpr hdim)).trans ?_
  apply (div_le_div_of_nonneg_right hsum hn'.le).trans_eq
  rw [add_div,mul_div_assoc,mul_div_assoc]
  rfl

private theorem sq_estimate {a b r : ℝ} (hr : 0 ≤ r) (h : r ≤ 2*a + b) :
    r ^ 2 ≤ 8 * a ^ 2 + 2 * b ^ 2 := by
  apply (pow_le_pow_left₀ hr h 2).trans
  linarith only [sq_nonneg (2*a-b)]

theorem padded_bound (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) (X : Matrix d n ℂ)
    (R : unitaryGroup d ℂ) (U : unitaryGroup n ℂ) :
    ‖R.val - (pad T hT U).val‖^2 ≤
      8 * ‖1 - T * Tᴴ‖^2 + 16 * ‖T - X‖^2 + 4 * ‖R.val * X - X * U.val‖^2 := by
  have h₁ : ‖R.val * T - T * U.val‖ ≤ 2 * ‖T - X‖ + ‖R.val * X - X * U.val‖ := by
    have he : R.val * T - T * U.val =
        (R.val * (T-X) - (T-X) * U.val) + (R.val * X - X * U.val) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add _ le_rfl
    apply (norm_sub_le _ _).trans
    rw [HS.left,HS.right,two_mul]
  have h₂ : ‖R.val - (pad T hT U).val‖ ≤ 2 * ‖1 - T * Tᴴ‖ + ‖R.val * T - T * U.val‖ := by
    have he : R.val - (pad T hT U).val =
        (R.val * (1 - T * Tᴴ) - (1 - T * Tᴴ)) + (R.val * T - T * U.val) * Tᴴ := by
      rw [pad_val,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,Matrix.sub_mul]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_sub_le _ _).trans
      rw [HS.left,two_mul]
    · rw [← Matrix.frobenius_norm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
        iso_mul T hT,Matrix.frobenius_norm_conjTranspose]
  linarith only [sq_estimate (norm_nonneg _) h₁,sq_estimate (norm_nonneg _) h₂]

end LinearTest.Correction
