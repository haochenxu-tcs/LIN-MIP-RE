import Recovery.AlgebraEdit

/-! # Polar factor of an expansion on the initial projection -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  {P B : Matrix n n ℂ} {A : Matrix m n ℂ}

theorem expansive_root (hb : Lower 1 B) :
    ∃ R : Matrix n n ℂ, Lower 1 R ∧ R * R = B := by
  have ht := hb.pd.posSemidef
  let U := ht.isHermitian.eigenvectorUnitary
  let t := ht.isHermitian.eigenvalues
  have h : B = diagOp U t := ht.isHermitian.spectral_theorem
  have hn : ∀ i, 0 ≤ t i := ht.eigenvalues_nonneg
  have hm (i : n) : 1 ≤ t i := by
    have hh := tr_prod_pos (atom_positive U i) hb.lower
    rw [one_smul,h,Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,diag_entry,
      atom_trace,Complex.one_re] at hh
    exact sub_nonneg.mp hh
  refine ⟨diagOp U (fun i => Real.sqrt (t i)),⟨zero_lt_one,?_⟩,?_⟩
  · rw [one_smul,← diag_one U,diag_sub]
    apply diag_pos
    intro i
    rw [sub_nonneg]
    nlinarith [Real.sqrt_nonneg (t i),Real.sq_sqrt (hn i),hm i]
  · rw [h,diag_mul]
    apply congrArg (diagOp U)
    funext i
    exact Real.mul_self_sqrt (hn i)

structure Stretch (A Y : Matrix m n ℂ) : Prop where
  initial : Projection (Yᴴ*Y)
  expand : ∃ D : Matrix n n ℂ, D.PosSemidef ∧ (Yᴴ*Y)*D=D ∧ A=Y + Y*D

theorem polar_expansion (hp : Projection P) (ha : A*P=A)
    (he : (Aᴴ*A-P).PosSemidef) :
    ∃ Y : Matrix m n ℂ, Yᴴ*Y=P ∧ Stretch A Y ∧ ∃ H : Matrix n n ℂ, Y=A*H := by
  let B := (Aᴴ*A-P) + 1
  have hb : Lower 1 B := ⟨zero_lt_one,by simpa [B] using he⟩
  obtain ⟨R,hr,hs⟩ := expansive_root hb
  have hd : (R-1).PosSemidef := by simpa using hr.lower
  have hu : Lower 1 (R+1) := ⟨zero_lt_one,by simpa using hr.pd.posSemidef⟩
  have h0 : (R-1)*(1-P)=0 := by
    have ht : (R+1)*(R-1)=B-1 := by
      rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,hs]
      abel
    have hz : (R+1)*((R-1)*(1-P))=0 := by
      rw [← Matrix.mul_assoc,ht]
      unfold B
      rw [add_sub_cancel_right,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
        Matrix.mul_assoc Aᴴ A P,ha,hp.square,sub_self]
    have hc := congrArg (fun Z => (R+1)⁻¹ * Z) hz
    dsimp only at hc
    rwa [← Matrix.mul_assoc,hu.left,Matrix.one_mul,Matrix.mul_zero] at hc
  have h1 : R*(1-P)=1-P := by
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at h0
    exact h0
  have h2 : R⁻¹*(1-P)=1-P :=
    calc _ = R⁻¹*(R*(1-P)) := by rw [h1]
         _ = _ := by rw [← Matrix.mul_assoc,hr.left,Matrix.one_mul]
  have h3 : (1-P)*R⁻¹=1-P := by
    simpa only [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hp.herm,hr.herm] using
      congrArg conjTranspose h2
  have hy : (A*R⁻¹)ᴴ*(A*R⁻¹)=P := by
    rw [conjTranspose_mul,hr.herm,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,
      show Aᴴ*A=B-(1-P) by unfold B;abel,← hs,Matrix.sub_mul,h3,Matrix.mul_assoc R R R⁻¹,
      hr.right,Matrix.mul_one,Matrix.mul_sub,h2,hr.left,sub_sub_cancel]
  refine ⟨A*R⁻¹,hy,⟨by rw [hy];exact hp,R-1,hd,?_,?_⟩,R⁻¹,rfl⟩
  · rw [hy]
    have hj := congrArg conjTranspose h0
    rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hp.herm,hd.isHermitian.eq,
      conjTranspose_zero,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hj
    exact hj.symm
  · rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,hr.left,Matrix.mul_one]
    abel

end LinearTest.Internal.Improvement
