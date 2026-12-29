import Recovery.AlgebraBlocks

/-! # The quadratic overlap needed in ALT (3.3), (3.15) and (4.11)

For A = r + S and B = A + F, the resolvent increment X satisfies
tr(A²X) = r tr(F − F B⁻¹ F). This controls the weighted overlap with
S², including when S is not a contraction. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n]
  {A B F S : Matrix n n ℂ} {r : ℝ}

omit [DecidableEq n] in
theorem psd_sq (h : S.PosSemidef) : (S*S).PosSemidef := by
  simpa only [h.isHermitian.eq] using posSemidef_conjTranspose_mul_self S

theorem Lower.square_overlap (ha : Lower r A) (hb : Lower r B)
    (h : B=A+F) (hf : Projection F) (hs : A=r•1+S) :
    ((S*S) * increment r A B).trace.re ≤ r * F.trace.re := by
  have hs' : S.PosSemidef := by simpa [hs] using ha.lower
  have hpos : (A*A-S*S).PosSemidef := by
    have hh := scale_pos ha.positive.le (ha.pd.posSemidef.add hs')
    convert hh using 1
    calc
      _ = (A-S)*A+S*(A-S) := by rw [Matrix.sub_mul,Matrix.mul_sub];abel
      _ = _ := by rw [show A-S=r•1 by rw [hs,add_sub_cancel_right],
        Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_add]
  have htrace := tr_prod_pos hpos (ha.increment_pos hb h hf)
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at htrace
  have h1 : A⁻¹-B⁻¹=A⁻¹*F*B⁻¹ := by
    simpa using ha.inv_dist hb (s:=1) (F:=F) (by simpa using h)
  have h2 : A * increment r A B = r • (F * B⁻¹) := by
    rw [increment,h1,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ha.right,Matrix.one_mul]
  have hz := tr_pos (hb.invpos.mul_mul_conjTranspose_same F)
  rw [hf.herm] at hz
  refine (sub_nonneg.mp htrace).trans ?_
  rw [Matrix.mul_assoc,h2,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,
    trace_mul_comm A,show A=B-F by rw [h,add_sub_cancel_right],Matrix.mul_sub,
    Matrix.mul_assoc F B⁻¹ B,hb.left,Matrix.mul_one,trace_sub,Complex.sub_re]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hz) ha.positive.le

theorem piece_square {f : ℕ → Matrix n n ℂ} {k : ℕ}
    (hr : 0 < r) (hr' : r ≤ 1) (hf : ∀ i < k, Projection (f i))
    (i : ℕ) (hi : i < k) :
    ((stack f i * stack f i) * piece r f i).trace.re ≤ r * (f i).trace.re := by
  have hL (j : ℕ) (hj : j ≤ k) : Lower r (resolventArg r f j) :=
    (resolvent_partial hr hr' f 0 j (fun m hm => hf m (lt_of_lt_of_le hm hj))).1
  exact (hL i hi.le).square_overlap (hL (i+1) hi) (resolventArg_succ r f i) (hf i hi) rfl

end LinearTest.Internal.Improvement
