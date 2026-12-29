import Recovery.AlgebraPartial

/-! # Rank-preserving editing of range projections -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  {P Q W X : Matrix n n ℂ}

theorem transport_positive (hp : Projection P) (hq : Projection Q) (hr : P.rank=Q.rank) :
    ∃ X : Matrix n n ℂ, Xᴴ*X=P ∧ X*Xᴴ=Q ∧ 0 ≤ X.trace.re := by
  obtain ⟨X,h1,h2⟩ := transport hp hq hr
  rcases le_total 0 X.trace.re with h|h
  · exact ⟨X,h1,h2,h⟩
  · exact ⟨-X,by rw [conjTranspose_neg,neg_mul_neg,h1],
      by rw [conjTranspose_neg,neg_mul_neg,h2],by rw [trace_neg,Complex.neg_re];exact neg_nonneg.mpr h⟩

theorem finish_bridge (hp : Projection P) (hq : Projection Q) (hr : P.rank=Q.rank)
    (hw : Projection (Wᴴ*W)) (hl : W*P=W) (hr' : Q*W=W) :
    ∃ V : Matrix n n ℂ, Vᴴ*V=P ∧ V*Vᴴ=Q ∧ W.trace.re ≤ V.trace.re := by
  have hs : (Wᴴ*W)*P=Wᴴ*W := by rw [Matrix.mul_assoc,hl]
  have ht : (W*Wᴴ)*Q=W*Wᴴ := by
    have he : Wᴴ*Q=Wᴴ := by simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hr'
    rw [Matrix.mul_assoc,he]
  have hp' := hw.sub hp hs
  have hq' := (range_proj hw).sub hq ht
  have heq : (P-Wᴴ*W).rank = (Q-W*Wᴴ).rank := by
    apply Nat.cast_injective (R:=ℝ)
    rw [← hp'.trace_rank,← hq'.trace_rank,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,
      hp.trace_rank,hq.trace_rank,hr,trace_mul_comm]
  obtain ⟨X,hx,hy,hn⟩ := transport_positive hp' hq' heq
  have hx' : Projection (Xᴴ*X) := hx.symm ▸ hp'
  have h1 : W*Xᴴ=0 := by
    have he : (Xᴴ*X)*Xᴴ=Xᴴ := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
        congrArg conjTranspose (partial_eq hx')
    calc
      _ = W*((Xᴴ*X)*Xᴴ) := by rw [he]
      _ = 0 := by rw [hx,← Matrix.mul_assoc,Matrix.mul_sub,hl,partial_eq hw,sub_self,Matrix.zero_mul]
  have h2 : Wᴴ*X=0 := by
    have he : Wᴴ*Q=Wᴴ := by simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hr'
    have hf : Wᴴ*(W*Wᴴ)=Wᴴ := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
        congrArg conjTranspose (partial_right hw)
    calc
      _ = Wᴴ*((X*Xᴴ)*X) := by rw [partial_right hx']
      _ = 0 := by rw [hy,← Matrix.mul_assoc,Matrix.mul_sub,he,hf,sub_self,Matrix.zero_mul]
  have h3 : X*Wᴴ=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg conjTranspose h1
  have h4 : Xᴴ*W=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg conjTranspose h2
  refine ⟨W+X,?_,?_,by rw [trace_add,Complex.add_re];exact le_add_of_nonneg_right hn⟩
  · rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h2,h4,hx]
    abel
  · rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h1,h3,hy]
    abel

theorem bridge (hp : Projection P) (hq : Projection Q) (hr : P.rank=Q.rank) :
    ∃ W : Matrix n n ℂ, Wᴴ*W=P ∧ W*Wᴴ=Q ∧ ‖W-P‖^2 ≤ ‖P-Q‖^2 := by
  obtain ⟨W,hw,h1,h2,h3⟩ := partial_bridge hp hq
  obtain ⟨V,hv,hv',hl⟩ := finish_bridge hp hq hr hw h1 h2
  have hpv : Projection (Vᴴ*V) := hv.symm ▸ hp
  have he : V*P=V := by rw [← hv,partial_eq hpv]
  have h4 : (Vᴴ*P).trace.re = V.trace.re := by
    rw [trace_mul_comm,← hp.herm,← conjTranspose_mul,he,trace_conjTranspose,Complex.star_def,
      Complex.conj_re]
  refine ⟨V,hv,hv',?_⟩
  rw [hp.distance hq,HS.sq_trace,conjTranspose_sub,hp.herm,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,hv,hp.square,trace_sub,trace_sub,trace_sub,trace_mul_comm P V,he,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,h4,hp.trace_rank,hq.trace_rank,hr]
  linarith only [h3,hl]

theorem replace_range {Y : Matrix n m ℂ} (hp : Projection P)
    (hq : Projection Q) (hr : P.rank=Q.rank) (hy : Y*Yᴴ=P) :
    ∃ Z : Matrix n m ℂ, Zᴴ*Z=Yᴴ*Y ∧ Z*Zᴴ=Q ∧ ‖Z-Y‖^2 ≤ ‖P-Q‖^2 := by
  obtain ⟨V,hv,hv',hl⟩ := bridge hp hq hr
  have he : P*Y=Y := by
    have hf : Projection ((Yᴴ)ᴴ*Yᴴ) := by rw [conjTranspose_conjTranspose,hy];exact hp
    have h := congrArg conjTranspose (partial_eq hf)
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hy,hp.herm] using h
  have h1 : V*P=V := by
    have hc : Projection (Vᴴ*V) := hv.symm ▸ hp
    rw [← hv,partial_eq hc]
  refine ⟨V*Y,?_,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,he]
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Y Yᴴ,hy,← Matrix.mul_assoc,h1,hv']
  · have hs : V*Y-Y=(V-P)*Y := by rw [Matrix.sub_mul,he]
    rw [hs,HS.sq_trace,conjTranspose_mul,trace_mul_comm,Matrix.mul_assoc,
      ← Matrix.mul_assoc Y Yᴴ,hy,← Matrix.mul_assoc,Matrix.sub_mul,h1,hp.square,
      trace_mul_comm,← HS.sq_trace]
    exact hl

end LinearTest.Internal.Improvement
