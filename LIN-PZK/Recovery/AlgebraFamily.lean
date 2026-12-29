import Recovery.AlgebraIncrement

/-! # Resolvent increments as a family of positive contractions

These estimates give the rank, total trace, overlap and energy inputs
to the spectral selection step. The first matrix in the list may be
the complementary projection. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {A B F : Matrix n n ℂ} {r : ℝ}

theorem Lower.increment_pos (ha : Lower r A) (hb : Lower r B) (h : B=A+F)
    (hf : Projection F) : (increment r A B).PosSemidef := by
  apply scale_pos ha.positive.le
  have h1 := ha.pd.posSemidef.mul_mul_conjTranspose_same (A⁻¹-B⁻¹)
  have h2 := hf.pos.mul_mul_conjTranspose_same B⁻¹
  rw [conjTranspose_sub,ha.herm,hb.herm,Matrix.sub_mul,ha.left,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.one_mul,
    Matrix.mul_assoc B⁻¹ A A⁻¹,ha.right,Matrix.mul_one] at h1
  rw [hb.herm,show F=B-A by rw [h,add_sub_cancel_left],Matrix.mul_sub,hb.left,
    Matrix.sub_mul,Matrix.one_mul] at h2
  convert h1.add h2 using 1
  abel

theorem Lower.increment_le (ha : Lower r A) (hb : Lower r B) :
    (1-increment r A B).PosSemidef := by
  rw [increment,smul_sub,sub_sub_eq_add_sub,add_sub_right_comm]
  exact (ha.upper le_rfl).add (scale_pos ha.positive.le hb.invpos)

theorem Lower.increment_rank (ha : Lower r A) (hb : Lower r B) (h : B=A+F) :
    (increment r A B).rank ≤ F.rank := by
  have h1 : A⁻¹-B⁻¹=A⁻¹*F*B⁻¹ := by
    simpa using ha.inv_dist hb (s:=1) (F:=F) (by simpa using h)
  rw [increment,h1,← Matrix.smul_mul,← Matrix.smul_mul]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem Lower.overlap_le (ha : Lower r A) (hb : Lower r B) (h : B=A+F)
    (hf : Projection F) : (F * B⁻¹).trace.re ≤ F.trace.re := by
  have h0 : (B⁻¹ - B⁻¹ * F * B⁻¹).PosSemidef := by
    have h1 := ha.pd.posSemidef.mul_mul_conjTranspose_same B⁻¹
    rwa [hb.herm,show A=B-F by rw [h,add_sub_cancel_right],Matrix.mul_sub,hb.left,
      Matrix.sub_mul,Matrix.one_mul] at h1
  have h2 := h0.mul_mul_conjTranspose_same F
  have h3 := hf.pos.mul_mul_conjTranspose_same (1-F*B⁻¹)
  rw [hf.herm,Matrix.mul_sub,Matrix.sub_mul] at h2
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,hb.herm,hf.herm,
    Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_one,Matrix.mul_one] at h3
  have hh : (F-F*B⁻¹*F).PosSemidef := by
    convert h2.add h3 using 1
    simp only [Matrix.mul_assoc]
    abel
  have ht := tr_pos hh
  rw [trace_sub,Complex.sub_re,trace_mul_comm (F * B⁻¹),← Matrix.mul_assoc F F,
    hf.square] at ht
  exact sub_nonneg.mp ht

theorem Lower.increment_overlap (ha : Lower r A) (hb : Lower r B) (h : B=A+F)
    (hf : Projection F) :
    ((A-r•(1:Matrix n n ℂ))*increment r A B).trace.re ≤ r * F.trace.re := by
  have h1 : A⁻¹-B⁻¹=A⁻¹*F*B⁻¹ := by
    simpa using ha.inv_dist hb (s:=1) (F:=F) (by simpa using h)
  have h2 : A * increment r A B = r • (F * B⁻¹) := by
    rw [increment,h1,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ha.right,Matrix.one_mul]
  rw [Matrix.sub_mul,h2,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,trace_smul,
    Complex.sub_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
  exact (sub_le_self _ (mul_nonneg ha.positive.le
    (tr_pos (ha.increment_pos hb h hf)))).trans
      (mul_le_mul_of_nonneg_left (ha.overlap_le hb h hf) ha.positive.le)

def piece (r : ℝ) (f : ℕ → Matrix n n ℂ) (i : ℕ) :=
  increment r (resolventArg r f i) (resolventArg r f (i+1))

theorem piece_sum (r : ℝ) (f : ℕ → Matrix n n ℂ) (k : ℕ) :
    ∑ i ∈ range k, piece r f i =
      r • (resolventArg r f 0)⁻¹ - r • (resolventArg r f k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,piece,increment,smul_sub,sub_add_sub_cancel]

variable {f : ℕ → Matrix n n ℂ} {k : ℕ}

theorem Lower.parts (hr : 0 < r) (hr' : r ≤ 1) (hf : ∀ i < k, Projection (f i)) :
    (1 - ∑ i ∈ range k, piece r f i).PosSemidef ∧
    ∀ i < k, (piece r f i).PosSemidef ∧ (1-piece r f i).PosSemidef ∧
      (piece r f i).rank ≤ (f i).rank ∧
      ((∑ j ∈ range i, f j) * piece r f i).trace.re ≤ r * (f i).trace.re := by
  have hL (i : ℕ) (hi : i ≤ k) : Lower r (resolventArg r f i) :=
    (resolvent_partial hr hr' f 0 i (fun j hj => hf j (lt_of_lt_of_le hj hi))).1
  constructor
  · rw [piece_sum,← smul_sub]
    exact (hL 0 (Nat.zero_le _)).increment_le (hL k le_rfl)
  intro i hi
  have ha := hL i hi.le
  have hb := hL (i+1) hi
  have h := resolventArg_succ r f i
  refine ⟨ha.increment_pos hb h (hf i hi),ha.increment_le hb,ha.increment_rank hb h,?_⟩
  have ht := ha.increment_overlap hb h (hf i hi)
  rw [show resolventArg r f i - r • 1 = ∑ j ∈ range i, f j by
    rw [resolventArg,add_sub_cancel_left]] at ht
  exact ht

theorem piece_boundary (hr : 0 < r) (hr' : r ≤ 1) (hf : ∀ i < k, Projection (f i))
    (u : Matrix n n ℂ) :
    r^5 * ∑ i ∈ range k, ‖bracket u (piece r f i)‖^2 ≤
      13060 * ∑ i ∈ range k, ‖bracket u (f i)‖^2 := by
  obtain ⟨ha,h⟩ := resolvent_partial hr hr' f u k hf
  have hs : r^2 * ∑ i ∈ range k, ‖bracket u (piece r f i)‖^2 ≤
      8 * (∑ i ∈ range k, cutSq (f i) (bracket u (resolventArg r f i)⁻¹)) +
      4 * (∑ i ∈ range k, ‖bracket u (f i)‖^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have h1 := (resolvent_partial hr hr' f u i
      (fun j hj => hf j (Nat.lt_trans hj hi'))).1
    have h2 := (resolvent_partial hr hr' f u (i+1)
      (fun j hj => hf j (Nat.lt_of_lt_of_le hj hi'))).1
    exact h1.increment_bound h2 (resolventArg_succ r f i) (hf i hi') hr' u
  have h3 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=3) hr.le hr')
    (show 0 ≤ ∑ i ∈ range k, ‖bracket u (f i)‖^2 from sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ r^3),h3,h,
    mul_nonneg hr.le (ha.potential_pos u)]

end LinearTest.Internal.Improvement
