import Recovery.AlgebraRank

/-! # Isometries between arbitrary projections of equal rank -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  {P Q : Matrix n n ℂ}

theorem partial_eq {Y : Matrix m n ℂ} (hp : Projection (Yᴴ*Y)) : Y*(Yᴴ*Y)=Y := by
  set S := Yᴴ*Y with hs
  apply sub_eq_zero.mp
  apply gram_zero
  rw [conjTranspose_sub,conjTranspose_mul,hp.herm,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,← Matrix.mul_assoc Yᴴ Y,← Matrix.mul_assoc (S*Yᴴ) Y,
    Matrix.mul_assoc S Yᴴ Y,← hs,hp.square,hp.square]
  abel

theorem range_proj {Y : Matrix m n ℂ} (hp : Projection (Yᴴ*Y)) : Projection (Y*Yᴴ) := by
  refine ⟨by rw [conjTranspose_mul,conjTranspose_conjTranspose],?_⟩
  rw [← Matrix.mul_assoc,Matrix.mul_assoc Y Yᴴ Y,partial_eq hp]

theorem partial_right {Y : Matrix m n ℂ} (hp : Projection (Yᴴ*Y)) : (Y*Yᴴ)*Y=Y := by
  rw [Matrix.mul_assoc,partial_eq hp]


theorem projection_spectrum (hp : Projection P) :
    ∃ U : unitaryGroup n ℂ, ∃ S : Finset n, P=cutProj U S := by
  let U := hp.pos.isHermitian.eigenvectorUnitary
  let t := hp.pos.isHermitian.eigenvalues
  have h : P=diagOp U t := hp.pos.isHermitian.spectral_theorem
  refine ⟨U,supp t,?_⟩
  rw [h,diag_cut]
  apply congrArg (diagOp U)
  funext i
  have h1 : atom U i * P = t i • atom U i := by rw [h,diagonal_action]
  have h2 := congrArg (fun Z => (atom U i * Z).trace.re) hp.square
  dsimp only at h2
  rw [← Matrix.mul_assoc,h1,Matrix.smul_mul,h1,trace_smul,trace_smul,atom_trace,
    Complex.smul_re,Complex.smul_re,Complex.one_re,smul_eq_mul,smul_eq_mul,mul_one] at h2
  by_cases hi : t i = 0
  · simp [ind,supp,hi]
  · have he : t i = 1 := mul_left_cancel₀ hi (h2.trans (mul_one _).symm)
    simp [ind,supp,he]

def columns (U : unitaryGroup n ℂ) (S : Finset n) : Matrix n S ℂ :=
  U.val.submatrix id Subtype.val

theorem columns_initial (U : unitaryGroup n ℂ) (S : Finset n) :
    (columns U S)ᴴ * columns U S = 1 := by
  rw [columns,conjTranspose_submatrix,← submatrix_mul _ _ _ id _ Function.bijective_id,show U.valᴴ*U.val=1 from U.property.1]
  ext i j
  simp [Matrix.one_apply,Subtype.val_inj]

theorem columns_final (U : unitaryGroup n ℂ) (S : Finset n) :
    columns U S * (columns U S)ᴴ = cutProj U S := by
  rw [cutProj,spectral]
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [columns,conjTranspose_apply,submatrix_apply,id_eq,
    mul_diagonal]
  rw [← sum_subtype S (fun _ => Iff.rfl) (fun k => U.val i k * star (U.val j k))]
  simp [mul_ite,ite_mul]

theorem transport (hp : Projection P) (hq : Projection Q) (hr : P.rank=Q.rank) :
    ∃ X : Matrix n n ℂ, Xᴴ*X=P ∧ X*Xᴴ=Q := by
  obtain ⟨U,S,hs⟩ := projection_spectrum hp
  obtain ⟨V,T,ht⟩ := projection_spectrum hq
  rw [hs,ht,cut_rank,cut_rank] at hr
  let e : S ≃ T := Fintype.equivOfCardEq (by simpa using hr)
  let B := (columns V T).submatrix id e
  have h1 : Bᴴ * B = 1 := by
    rw [show B=(columns V T).submatrix id e from rfl,conjTranspose_submatrix,
      ← submatrix_mul _ _ _ id _ Function.bijective_id,columns_initial]
    ext i j
    simp [Matrix.one_apply]
  have h2 : B * Bᴴ = Q := by
    rw [show B=(columns V T).submatrix id e from rfl,conjTranspose_submatrix,
      submatrix_mul_equiv,submatrix_id_id,columns_final,ht]
  refine ⟨B * (columns U S)ᴴ,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Bᴴ,h1,Matrix.one_mul,columns_final,hs]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (columns U S)ᴴ,columns_initial,Matrix.one_mul,h2]

end LinearTest.Internal.Improvement
