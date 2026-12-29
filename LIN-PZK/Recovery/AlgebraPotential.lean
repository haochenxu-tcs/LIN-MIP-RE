import Recovery.AlgebraWeighted

/-! # One discrete substep of the resolvent estimate

The weighted square is used directly for arbitrary matrices u.
There is no reduction to self-adjoint unitaries by a block dilation. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {A B D E F : Matrix n n ℂ} {r s : ℝ}

def pair (V X : Matrix n n ℂ) := (Vᴴ*X).trace.re

omit [DecidableEq n] in
theorem pair_symm (V X : Matrix n n ℂ) : pair V X = pair X V := by
  rw [pair,pair,← Complex.conj_re (Vᴴ*X).trace,← Complex.star_def,
    ← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]

theorem pair_weighted (V X : Matrix n n ℂ) (r : ℝ) :
    2 * r * pair V X ≤ 16 * ‖V‖^2 + r^2/16 * ‖X‖^2 := by
  have h := sq_nonneg ‖(4:ℝ) • V - (r/4) • X‖
  have hp := pair_symm V X
  simp only [HS.sq_trace,conjTranspose_sub,conjTranspose_smul,star_trivial,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] at h
  rw [HS.sq_trace,HS.sq_trace]
  unfold pair at hp ⊢
  rw [← hp] at h
  linarith only [h]

omit [DecidableEq n] in
theorem pair_split (hf : Projection F) (V X : Matrix n n ℂ) (hv : V*F+F*V=V) :
    pair V X = pair V (X*F) + pair V (F*X) := by
  calc
    pair V X = pair (V*F+F*V) X := by rw [hv]
    _ = _ := by
      unfold pair
      rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,hf.herm,Matrix.add_mul,
        trace_add,Complex.add_re,Matrix.mul_assoc,trace_mul_comm F,
        Matrix.mul_assoc Vᴴ X F,Matrix.mul_assoc]

theorem pair_corner (hf : Projection F) (V X : Matrix n n ℂ)
    (hv : V*F+F*V=V) (r : ℝ) :
    2*r * pair V X ≤ 32 * ‖V‖^2 + r^2/16 * cutSq F X := by
  rw [pair_split hf V X hv,cutSq]
  linarith only [pair_weighted V (X*F) r,pair_weighted V (F*X) r]

theorem weighted_symm (hd : Dᴴ=D) (W V : Matrix n n ℂ) :
    (Wᴴ*D*V*D).trace.re = pair V (D*W*D) := by
  rw [pair_symm,pair,conjTranspose_mul,hd,conjTranspose_mul,hd]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm D]
  simp only [Matrix.mul_assoc]

theorem quad_polarize (hd : Dᴴ=D) (W V : Matrix n n ℂ) (s : ℝ) :
    quad D D (W+s•V) = quad D D W + 2*s * pair V (D*W*D) + s^2 * quad D D V := by
  have h := weighted_symm hd W V
  simp only [quad,pair,conjTranspose_add,conjTranspose_smul,star_trivial,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    trace_add,trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul,
    Matrix.mul_assoc] at h ⊢
  rw [h]
  ring

def bracket (u X : Matrix n n ℂ) : Matrix n n ℂ := u*X-X*u

def potential (u A : Matrix n n ℂ) := quad A⁻¹ A⁻¹ (bracket u A)

theorem Lower.potential_pos (ha : Lower r A) (u : Matrix n n ℂ) : 0 ≤ potential u A :=
  quad_pos ha.invpos ha.invpos _

theorem Lower.step (ha : Lower r A) (hb : Lower r B) (h : B=A+s•F)
    (hf : Projection F) (hs : 0 ≤ s) (hsmall : 2*s ≤ r) (u : Matrix n n ℂ) :
    r * potential u B + s*r^2/16 * cutSq F (bracket u A⁻¹) ≤
      r * potential u A + 34*s * ‖bracket u F‖^2 := by
  let V := bracket u F
  let W := bracket u A
  let X := A⁻¹*W*A⁻¹
  have hv : V*F + F*V = V := by
    unfold V bracket
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc u F F,← Matrix.mul_assoc F F u,
      hf.square,Matrix.mul_assoc F u F]
    abel
  have hx : X = -bracket u A⁻¹ := by
    unfold X W bracket
    rw [Matrix.mul_sub,← Matrix.mul_assoc A⁻¹ A u,ha.left,Matrix.one_mul,Matrix.sub_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,ha.right,Matrix.mul_one,neg_sub]
  have he : cutSq F X = cutSq F (bracket u A⁻¹) := by
    rw [hx,cutSq,cutSq,Matrix.neg_mul,Matrix.mul_neg,norm_neg,norm_neg]
  have hw : bracket u B = W + s • V := by
    unfold W V bracket
    rw [h,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
    abel
  have h1 := ha.quad_shift hb h hf hs hsmall W V
  rw [quad_polarize ha.herm W V] at h1
  have h2 := pair_corner hf V X hv r
  have h3 : r*s * quad A⁻¹ A⁻¹ V ≤ ‖V‖^2 := by
    refine le_trans ?_ (ha.quad_upper V)
    apply mul_le_mul_of_nonneg_right _ (quad_pos ha.invpos ha.invpos _)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith only [hsmall,hs]) ha.positive.le
  rw [potential,potential,hw,← he]
  change r * quad B⁻¹ B⁻¹ (W+s•V) + s*r^2/16 * cutSq F X ≤
      r * quad A⁻¹ A⁻¹ W + 34*s * ‖V‖^2
  unfold X at h2 ⊢
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hs,mul_le_mul_of_nonneg_left h3 hs]

end LinearTest.Internal.Improvement
