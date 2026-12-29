import Advance.BlockGap

/-! # Completing polar partial isometries inside a rectangular block -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}

variable {Q A W : Matrix n n ℂ} {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
  {σ μ ρ : ℝ}
attribute [local instance] Matrix.frobeniusNormedSpace

theorem take_rank (hp : Projection P) (k : ℕ) (hk : k ≤ P.rank) :
    ∃ T : Matrix n n ℂ, Projection T ∧ T*P=T ∧ T.rank=k := by
  obtain ⟨U,S,h⟩ := projection_spectrum hp
  rw [h,cut_rank] at hk
  obtain ⟨T,ht,he⟩ := Finset.exists_subset_card_eq hk
  exact ⟨cutProj U T,cut_projection _ _,by rw [h];exact cut_sub U ht,
    by rw [cut_rank];exact he⟩

theorem rectangular_extend (hp : Projection P) (hq : Projection Q)
    (hle : P.trace.re ≤ Q.trace.re)
    (hy : Projection (Wᴴ*W)) (hl : P*W=W) (hr : W*Q=W) :
    ∃ X : Matrix n n ℂ, X*Xᴴ=P ∧ X*Q=X ∧ Xᴴ*W=Wᴴ*W := by
  have hh : Wᴴ*P=Wᴴ := by
    simpa only [conjTranspose_mul,hp.herm] using congrArg conjTranspose hl
  have hi : (W*Wᴴ)*P=W*Wᴴ := by rw [Matrix.mul_assoc,hh]
  have hj : (Wᴴ*W)*Q=Wᴴ*W := by rw [Matrix.mul_assoc,hr]
  have hrp := (range_proj hy).sub hp hi
  have hrq := hy.sub hq hj
  have hk : (P-W*Wᴴ).rank ≤ (Q-Wᴴ*W).rank := by
    have h : ((P-W*Wᴴ).rank : ℝ) ≤ ((Q-Wᴴ*W).rank : ℝ) := by
      rw [← hrp.trace_rank,← hrq.trace_rank,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,
        trace_mul_comm W]
      linarith only [hle]
    exact_mod_cast h
  obtain ⟨T,ht,hs,hk'⟩ := take_rank hrq _ hk
  obtain ⟨Z,hz,hz'⟩ := transport ht hrp hk'
  have hpz : Projection (Zᴴ*Z) := hz.symm ▸ ht
  have hZ : Z*T=Z := by rw [← hz,partial_eq hpz]
  have hZ' : Z*(Q-Wᴴ*W)=Z := Projection.trans hZ hs
  have hZQ : Z*Q=Z := Projection.trans hZ' (by rw [Matrix.sub_mul,hq.square,hj])
  have h1 : Z*Wᴴ=0 := by
    have h : W*(Q-Wᴴ*W)=0 := by rw [Matrix.mul_sub,hr,partial_eq hy,sub_self]
    have h' := congrArg conjTranspose h
    rw [conjTranspose_mul,hrq.herm,conjTranspose_zero] at h'
    calc
      _ = Z*(Q-Wᴴ*W)*Wᴴ := by rw [hZ']
      _ = 0 := by rw [Matrix.mul_assoc,h',Matrix.mul_zero]
  have h2 : W*Zᴴ=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg conjTranspose h1
  have h3 : Zᴴ*W=0 := by
    have h : (P-W*Wᴴ)*Z=Z := by rw [← hz',partial_right hpz]
    have h' := congrArg conjTranspose h
    rw [conjTranspose_mul,hrp.herm] at h'
    calc
      _ = Zᴴ*(P-W*Wᴴ)*W := by rw [h']
      _ = 0 := by rw [Matrix.mul_assoc,Matrix.sub_mul,hl,partial_right hy,sub_self,Matrix.mul_zero]
  refine ⟨W+Z,?_,by rw [Matrix.add_mul,hr,hZQ],
    by rw [conjTranspose_add,Matrix.add_mul,h3,add_zero]⟩
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h1,h2,hz']
  abel

theorem rectangular_polar (hp : Projection P) (hq : Projection Q)
    (hle : P.trace.re ≤ Q.trace.re)
    (hl : P*V=V) (hr : V*Q=V) (hR : Rᴴ=R) (he : R*R=Vᴴ*V) :
    ∃ X : Matrix n n ℂ, X*Xᴴ=P ∧ X*Q=X ∧ Xᴴ*V=R := by
  obtain ⟨D,hd,hi,K,hk⟩ := range_projection R
  obtain ⟨U,hu⟩ := polar_root hR he
  have hQ : Q*R=R := by
    have hz : R*(1-Q)=0 := by
      apply gram_zero
      rw [conjTranspose_mul,hR,Matrix.mul_assoc,← Matrix.mul_assoc R,he,
        Matrix.mul_assoc Vᴴ,Matrix.mul_sub V,Matrix.mul_one,hr,sub_self,
        Matrix.mul_zero,Matrix.mul_zero]
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hz
    simpa only [conjTranspose_mul,hR,hq.herm] using congrArg conjTranspose hz.symm
  have hD : Q*D=D := by rw [← hk,← Matrix.mul_assoc,hQ]
  have hD' : D*Q=D := by
    simpa only [conjTranspose_mul,hq.herm,hd.herm] using congrArg conjTranspose hD
  let W := U.val*D
  have hw : Wᴴ*W=D := by
    unfold W
    rw [conjTranspose_mul,hd.herm,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,
      show U.valᴴ*U.val=1 from U.property.1,Matrix.one_mul,hd.square]
  have hW : P*W=W := by
    unfold W
    rw [← hk,← Matrix.mul_assoc U.val R,hu,← Matrix.mul_assoc,hl]
  obtain ⟨X,hx,hx',hf⟩ := rectangular_extend hp hq hle
    (W:=W) (by rw [hw];exact hd) hW (by unfold W;rw [Matrix.mul_assoc,hD'])
  have hv : W*R=V := by unfold W;rw [Matrix.mul_assoc,hi,hu]
  exact ⟨X,hx,hx',by rw [← hv,← Matrix.mul_assoc,hf,hw,hi]⟩

end LinearTest.Internal.Improvement
