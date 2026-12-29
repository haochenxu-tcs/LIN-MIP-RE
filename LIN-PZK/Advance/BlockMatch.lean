import Advance.BlockGap

/-! # Detecting a sparse exceptional set of rectangular blocks

An edge is witnessed by a partial isometry with a large defect under
F²−F. Disjoint witnesses may be added, with no dimension-dependent loss.
The relation may be oriented and loops are allowed.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}

variable {Q X Y : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : ℝ}
  {E : I → Matrix n n ℂ}

def testEdge (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ) (P Q : Matrix n n ℂ) : Prop :=
  P.trace.re ≤ Q.trace.re ∧
  ∃ X : Matrix n n ℂ, X*Xᴴ=P ∧ P*X=X ∧ X*Q=X ∧
    ρ^6 * Q.trace.re ≤ 4 * ‖F (F X)-F X‖^2

omit [DecidableEq n] in
theorem disjoint_gram (hp : Projection P) (hX : P*X=X) (hY : P*Y=0) :
    Xᴴ*Y=0 := by
  have hh : Xᴴ*P=Xᴴ := by
    simpa only [conjTranspose_mul,hp.herm] using congrArg conjTranspose hX
  calc
    _ = Xᴴ*P*Y := by rw [hh]
    _ = 0 := by rw [Matrix.mul_assoc,hY,Matrix.mul_zero]

theorem sum_contractive (hp : Projection P) (hq : Projection Q)
    (hx : X*Xᴴ=P) (hl : P*X=X) (hr : X*Q=X)
    (hy : (1-Yᴴ*Y).PosSemidef) (hL : P*Y=0) (hR : Y*Q=0) :
    (1-(X+Y)ᴴ*(X+Y)).PosSemidef := by
  have h1 := disjoint_gram hp hl hL
  have h2 : Yᴴ*X=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg conjTranspose h1
  have h3 : Y*Xᴴ=0 := by
    have h : Q*Xᴴ=Xᴴ := by
      simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hr
    calc
      _ = Y*(Q*Xᴴ) := by rw [h]
      _ = 0 := by rw [← Matrix.mul_assoc,hR,Matrix.zero_mul]
  have h4 : Projection (Xᴴ*X) := by
    have h5 : Projection ((Xᴴ)ᴴ*Xᴴ) := by rw [conjTranspose_conjTranspose,hx];exact hp
    simpa only [conjTranspose_conjTranspose] using range_proj h5
  let T := 1-Xᴴ*X
  have ht : Projection T := h4.sub Projection.one (Matrix.mul_one _)
  have htY : Y*T=Y := by
    unfold T
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h3,Matrix.zero_mul,sub_zero]
  have htY' : T*Yᴴ=Yᴴ := by
    simpa only [conjTranspose_mul,ht.herm] using congrArg conjTranspose htY
  have h := hy.conjTranspose_mul_mul_same T
  rw [ht.herm,Matrix.mul_sub T 1 (Yᴴ*Y),Matrix.mul_one,Matrix.sub_mul T (T*(Yᴴ*Y)) T,ht.square,← Matrix.mul_assoc T Yᴴ Y,
    htY',Matrix.mul_assoc,htY] at h
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h1,h2,add_zero,
    zero_add,← sub_sub]
  exact h

theorem sum_defect_sq (hp : Projection P) (hX : P*X=X) (hY : P*Y=0)
    (hf : ∀ Z, F (P*Z)=P*F Z) :
    ‖F (F (X+Y))-F (X+Y)‖^2 =
      ‖F (F X)-F X‖^2 + ‖F (F Y)-F Y‖^2 := by
  let A := F (F X)-F X
  let B := F (F Y)-F Y
  have ha : P*A=A := by unfold A;rw [Matrix.mul_sub,← hf,← hf,hX]
  have hb : P*B=0 := by unfold B;rw [Matrix.mul_sub,← hf,← hf,hY,map_zero,map_zero,sub_self]
  have h1 := disjoint_gram hp ha hb
  have h2 : Bᴴ*A=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg conjTranspose h1
  rw [map_add,map_add,add_sub_add_comm]
  change ‖A+B‖^2=‖A‖^2+‖B‖^2
  rw [HS.sq_trace,HS.sq_trace,HS.sq_trace,conjTranspose_add,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_add,h1,h2,add_zero,zero_add,trace_add,Complex.add_re]

end LinearTest.Internal.Improvement
