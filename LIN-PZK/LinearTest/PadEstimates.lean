import LinearTest.WeightedCorrection
import LinearTest.AtomFamily

/-!
# Word residuals under dimension enlargement (P Lemma G.1)

Extension by the identity preserves word evaluation. A negative target
costs exactly four times the relative dimension of the added complement
in squared normalized Frobenius distance, in addition to the residual on
the original space evaluated with the new normalization.
-/
noncomputable section
namespace LinearTest.Correction
open Matrix Words
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {n d I : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
    (T : Matrix d n ℂ) (hT : Tᴴ * T = 1)

theorem pad_dist (hd : Fintype.card n ≤ Fintype.card d) (V W : unitaryGroup n ℂ) :
    HS.dist₂ (pad T hT V) (pad T hT W) ≤ HS.dist₂ V W := by
  rw [HS.dist₂,HS.dist₂,pad_norm]
  cases isEmpty_or_nonempty n with
  | inl h =>
    have hz : V.val - W.val = 0 := Subsingleton.elim _ _
    simp [hz]
  | inr h =>
    apply div_le_div_of_nonneg_left (norm_nonneg _) _ (Real.sqrt_le_sqrt (Nat.cast_le.mpr hd))
    positivity

theorem pad_word (Y : I → unitaryGroup n ℂ) (w : List (I × Bool)) :
    word (Atom.orient (fun i => pad T hT (Y i))) w = pad T hT (word (Atom.orient Y) w) := by
  induction w with
  | nil => rw [word,word,map_one]
  | cons a w ih =>
    rw [word,word,map_mul,ih]
    rcases a with ⟨i,b⟩
    cases b <;> simp [Atom.orient]

theorem pad_word_dist (hd : Fintype.card n ≤ Fintype.card d)
    (Y : I → unitaryGroup n ℂ) (w : List (I × Bool)) :
    HS.dist₂ (word (Atom.orient (fun i => pad T hT (Y i))) w) 1 ≤
      HS.dist₂ (word (Atom.orient Y) w) 1 := by
  rw [pad_word]
  simpa only [map_one] using pad_dist T hT hd (word (Atom.orient Y) w) 1

omit [DecidableEq d] in
private theorem orthogonal_sq {A B : Matrix d d ℂ} (h : Aᴴ * B = 0) :
    ‖A + B‖^2 = ‖A‖^2 + ‖B‖^2 := by
  have ht := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at ht
  rw [HS.sq_trace, HS.sq_trace, HS.sq_trace, conjTranspose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, h, ht, add_zero, zero_add, trace_add, Complex.add_re]

include hT in
theorem complement_sq :
    ‖1 - T * Tᴴ‖^2 = (Fintype.card d : ℝ) - Fintype.card n := by
  have hu : (1 - T * Tᴴ) * T = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hT,Matrix.mul_one,sub_self]
  rw [HS.sq_trace,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
    hu, Matrix.zero_mul,sub_zero,trace_sub,trace_mul_comm,hT,trace_one,trace_one]
  simp

theorem pad_neg_sq (V : unitaryGroup n ℂ) :
    HS.dist₂ (pad T hT V) (-1)^2 =
      HS.dist₂ (pad T hT V) (pad T hT (-1))^2 +
      4 * ((Fintype.card d : ℝ) - Fintype.card n) / Fintype.card d := by
  let B := (1 : Matrix d d ℂ) - T * Tᴴ
  let A := (pad T hT V).val - (pad T hT (-1)).val
  have he : Tᴴ * B = 0 := by
    unfold B
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hT,Matrix.one_mul,sub_self]
  have ha : Aᴴ * B = 0 := by
    unfold A
    rw [pad_val,pad_val,add_sub_add_right_eq_sub,← Matrix.sub_mul,← Matrix.mul_sub,conjTranspose_mul,
      conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,Matrix.mul_assoc,he,
      Matrix.mul_zero,Matrix.mul_zero]
  have hb : ‖B+B‖^2 = 4 * ((Fintype.card d : ℝ) - Fintype.card n) := by
    rw [← complement_sq T hT,← two_smul ℝ B,norm_smul,Real.norm_of_nonneg (by norm_num)]
    unfold B
    ring
  have hm : (pad T hT (-1)).val = -1 + (B+B) := by
    rw [pad_val]
    change T * (-1 : Matrix n n ℂ) * Tᴴ + B = _
    rw [Matrix.mul_neg, Matrix.mul_one,Matrix.neg_mul]
    unfold B
    abel
  have ht : (pad T hT V).val - (-1 : unitaryGroup d ℂ).val = A + (B+B) := by
    unfold A
    rw [hm]
    change (pad T hT V).val - (-1 : Matrix d d ℂ) = _
    abel
  have hp : Aᴴ * (B+B) = 0 := by rw [Matrix.mul_add,ha,zero_add]
  rw [HS.dist₂,HS.dist₂,div_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),ht,
    orthogonal_sq hp,hb,add_div]

theorem pad_word_neg_sq (hd : Fintype.card n ≤ Fintype.card d)
    (Y : I → unitaryGroup n ℂ) (w : List (I × Bool)) :
    HS.dist₂ (word (Atom.orient (fun i => pad T hT (Y i))) w) (-1)^2 ≤
      HS.dist₂ (word (Atom.orient Y) w) (-1)^2 +
        4 * ((Fintype.card d : ℝ) - Fintype.card n) / Fintype.card d := by
  rw [pad_word,pad_neg_sq]
  apply add_le_add_right
  apply pow_le_pow_left₀ _ (pad_dist T hT hd _ _)
  unfold HS.dist₂
  positivity

end LinearTest.Correction
