import Recovery.AlgebraResolvent

/-! # Boundary energy of successive resolvent differences

The proof works with the two resolvent identities directly. This avoids
square-root perturbation bounds. It gives a power five estimate in place
of power four, which still suffices for the rank-sensitive coarea bound.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {n : Type} [Fintype n] [DecidableEq n] {A B F : Matrix n n ℂ} {r : ℝ}

omit [DecidableEq n] in
theorem right_estimate (h : Aᴴ=A)
    (hb : ∀ Y : Matrix n n ℂ, ‖A*Y‖ ≤ 1 * ‖Y‖) (Y : Matrix n n ℂ) :
    ‖Y*A‖ ≤ ‖Y‖ := by
  have he := hb Yᴴ
  have hn (X : Matrix n n ℂ) : ‖Xᴴ‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [HS.sq_trace,HS.sq_trace,conjTranspose_conjTranspose,trace_mul_comm]
  rwa [← hn (A*Yᴴ),conjTranspose_mul,conjTranspose_conjTranspose,h,hn,one_mul] at he

theorem Lower.scaled (ha : Lower r A) :
    ∀ Y : Matrix n n ℂ, ‖(r • A⁻¹)*Y‖ ≤ 1 * ‖Y‖ := by
  intro Y
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hh := (ha.upper le_rfl).add (scale_pos ha.positive.le ha.squares)
  rw [smul_sub,sub_add_sub_cancel] at hh
  have h := tr_pos (hh.conjTranspose_mul_mul_same Y)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,trace_sub,Complex.sub_re] at h
  rw [HS.sq_trace,HS.sq_trace,conjTranspose_mul,conjTranspose_smul,star_trivial,ha.herm,
    ← Matrix.mul_assoc,Matrix.mul_assoc Yᴴ]
  simp only [Matrix.mul_smul,Matrix.smul_mul] at h ⊢
  exact sub_nonneg.mp h

def increment (r : ℝ) (A B : Matrix n n ℂ) := r • (A⁻¹-B⁻¹)

omit [DecidableEq n] in
theorem bracket_product (u X Y : Matrix n n ℂ) :
    bracket u (X*Y) = bracket u X * Y + X * bracket u Y := by
  simp only [bracket,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

theorem Lower.change_bracket (ha : Lower r A) (hb : Lower r B) (h : B=A+F)
    (u : Matrix n n ℂ) :
    let X := bracket u A⁻¹
    let V := bracket u F
    let M := r • B⁻¹
    r • bracket u (increment r A B) =
      r • (X * F * M) + M * V * M + r • (M * (F * X)) - M * (F * X) * F * M := by
  intro X V M
  have h1 : A⁻¹-B⁻¹=A⁻¹*F*B⁻¹ := by
    simpa using ha.inv_dist hb (s:=1) (F:=F) (by simpa using h)
  have h2 : A⁻¹-B⁻¹=B⁻¹*F*A⁻¹ := by
    simpa using ha.inv_dist' hb (s:=1) (F:=F) (by simpa using h)
  let Y := bracket u B⁻¹
  have h3 : X - Y = Y*F*A⁻¹ + B⁻¹*V*A⁻¹ + B⁻¹*F*X := by
    have he : X - Y = bracket u (A⁻¹-B⁻¹) := by
      simp only [X,Y,bracket,Matrix.mul_sub,Matrix.sub_mul]
      abel
    rw [he,h2,bracket_product,bracket_product,Matrix.add_mul]
  have h4 : A⁻¹ * (1 - F*B⁻¹) = B⁻¹ := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← h1,sub_sub_cancel]
  have h5 := congrArg (fun Z => Z * (1-F*B⁻¹)) h3
  dsimp only at h5
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc (Y*F),h4,
    Matrix.mul_assoc (B⁻¹*V),h4,Matrix.sub_mul,Matrix.mul_sub X,Matrix.mul_sub Y,
    Matrix.mul_one,Matrix.mul_one,Matrix.mul_sub (B⁻¹*F*X),Matrix.mul_one,
    ← Matrix.mul_assoc Y F] at h5
  have he : bracket u (increment r A B) = r • (X - Y) := by
    simp only [increment,bracket,X,Y,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.sub_mul,← smul_sub]
    congr 1
    abel
  have h6 : X-Y = X*F*B⁻¹ + B⁻¹*V*B⁻¹ + B⁻¹*F*X - B⁻¹*F*X*F*B⁻¹ := by
    rw [← Matrix.mul_assoc X F,← Matrix.mul_assoc (B⁻¹*F*X) F] at h5
    calc
      X-Y = (X-X*F*B⁻¹-(Y-Y*F*B⁻¹)) + (X*F*B⁻¹-Y*F*B⁻¹) := by abel
      _ = _ := by rw [h5];abel
  rw [he,h6]
  simp only [M,smul_add,smul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

omit [DecidableEq n] in
private theorem scaled_le (hr : 0 < r) (hr' : r ≤ 1) (X : Matrix n n ℂ) :
    ‖r • X‖ ≤ ‖X‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_of_le_one_left (norm_nonneg _) hr'

theorem Lower.increment_bound (ha : Lower r A) (hb : Lower r B) (h : B=A+F)
    (hf : Projection F) (hr : r ≤ 1) (u : Matrix n n ℂ) :
    r^2 * ‖bracket u (increment r A B)‖^2 ≤
      8 * cutSq F (bracket u A⁻¹) + 4 * ‖bracket u F‖^2 := by
  let X := bracket u A⁻¹
  let V := bracket u F
  let M := r • B⁻¹
  have hl (Y : Matrix n n ℂ) : ‖M*Y‖ ≤ ‖Y‖ := by simpa only [M,one_mul] using hb.scaled Y
  have ht (Y : Matrix n n ℂ) : ‖Y*M‖ ≤ ‖Y‖ := by
    exact right_estimate (A:=M) (by unfold M;rw [conjTranspose_smul,star_trivial,hb.herm]) hb.scaled Y
  have hf' (Y : Matrix n n ℂ) : ‖Y*F‖ ≤ ‖Y‖ := right_estimate hf.herm hf.bound Y
  have hm : ‖r • bracket u (increment r A B)‖ ≤ ‖X*F‖ + ‖V‖ + ‖F*X‖ + ‖F*X‖ := by
    rw [ha.change_bracket hb h u]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · exact (scaled_le ha.positive hr _).trans (ht _)
    · exact (ht _).trans (hl _)
    · exact (scaled_le ha.positive hr _).trans (hl _)
    · exact (ht _).trans ((hf' _).trans (hl _))
  have he := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha.positive,mul_pow] at he
  change _ ≤ 8 * cutSq F X + 4 * ‖V‖^2
  rw [cutSq]
  linarith only [he,sq_nonneg (‖X*F‖-‖V‖),sq_nonneg (‖X*F‖-‖F*X‖),
    sq_nonneg (‖V‖-‖F*X‖),sq_nonneg ‖X*F‖]

end LinearTest.Internal.Improvement
