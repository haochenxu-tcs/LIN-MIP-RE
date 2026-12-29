import Advance.LineLift

/-! # Filling unused target coordinates by the identity -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

variable {I Z : Type} [Fintype I] [Fintype Z]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z} {f : ∀ i, Y i ↪ Z}

variable [DecidableEq Z] [∀ i, DecidableEq (X i)]

def completeAmbient (e : ∀ i, X i ↪ Z) (B : ∀ i, Matrix (X i) (X i) ℂ) :=
  1 + ambientBlocks e e (fun i => B i - 1)

theorem complete_left (he : Halo.Separate e) (B : ∀ i, Matrix (X i) (X i) ℂ) (i : I) :
    completeAmbient e B * pointColumns (e i) = pointColumns (e i) * B i := by
  rw [completeAmbient,Matrix.add_mul,Matrix.one_mul,ambient_left he,Matrix.mul_sub,
    Matrix.mul_one]
  abel

theorem complete_sign (he : Halo.Separate e) (B : ∀ i, Matrix (X i) (X i) ℂ)
    (hs : ∀ i, (B i)ᴴ = B i ∧ B i * B i = 1) :
    (completeAmbient e B)ᴴ = completeAmbient e B ∧
    completeAmbient e B * completeAmbient e B = 1 := by
  constructor
  · rw [completeAmbient,conjTranspose_add,conjTranspose_one,ambientBlocks,conjTranspose_sum]
    refine congrArg (1 + ·) (sum_congr rfl fun i _ => ?_)
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_sub,
      conjTranspose_one,(hs i).1,Matrix.mul_assoc]
  · let N := completeAmbient e B
    have hn : N * ambientBlocks e e (fun i => B i - 1) =
        -ambientBlocks e e (fun i => B i - 1) := by
      rw [ambientBlocks,Matrix.mul_sum,← Finset.sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hb : B i * (B i - 1) = -(B i - 1) := by
        rw [Matrix.mul_sub,Matrix.mul_one,(hs i).2,neg_sub]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show N * pointColumns (e i) =
        pointColumns (e i) * B i from complete_left he B i,Matrix.mul_assoc _ (B i),
        hb,Matrix.mul_neg,Matrix.neg_mul]
    change N * (1 + ambientBlocks e e (fun i => B i - 1)) = 1
    rw [Matrix.mul_add,Matrix.mul_one,hn]
    unfold N completeAmbient
    abel

theorem restricted_sign {X : Type} [Fintype X] [DecidableEq X] (e : X ↪ Z)
    {M : Matrix Z Z ℂ} {B : Matrix X X ℂ}
    (hs : Mᴴ = M) (hu : M*M = 1) (h : (pointColumns e)ᴴ * M = B * (pointColumns e)ᴴ) :
    Bᴴ = B ∧ B*B = 1 := by
  have hi := pointColumns_isometry e.injective
  have hb : (pointColumns e)ᴴ * M * pointColumns e = B := by
    rw [h,Matrix.mul_assoc,hi,Matrix.mul_one]
  constructor
  · conv_lhs => rw [← hb]
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hs,← Matrix.mul_assoc,hb]
  · have hh := congrArg (fun T => (pointColumns e)ᴴ * T * pointColumns e) hu
    dsimp only at hh
    rw [← Matrix.mul_assoc,h,Matrix.mul_assoc B,Matrix.mul_assoc B,hb,Matrix.mul_one,hi] at hh
    exact hh

omit [DecidableEq Z] [∀ i, DecidableEq (X i)] in
theorem exact_by_columns {M N : Matrix Z Z ℂ} {B : ∀ i, Matrix (X i) (X i) ℂ}
    {D : ∀ i, Matrix (Y i) (Y i) ℂ}
    {W : ∀ i, Matrix (Y i) (X i) ℂ}
    (h : ∀ i, (pointColumns (e i))ᴴ * M = B i * (pointColumns (e i))ᴴ)
    (hn : ∀ i, N * pointColumns (f i) = pointColumns (f i) * D i)
    (hw : ∀ i, W i * B i = D i * W i) :
    ambientBlocks e f W * M = N * ambientBlocks e f W := by
  rw [ambientBlocks,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc N,← Matrix.mul_assoc N,hn,Matrix.mul_assoc,h,← Matrix.mul_assoc,
    Matrix.mul_assoc (pointColumns (f i)),hw,← Matrix.mul_assoc]

end LinearTest.Path
