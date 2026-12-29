import Advance.LineSums

/-! # Simultaneous block embeddings into the ambient matrix algebra -/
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

theorem restricted_norm {X Y : Type} [Fintype X] [Fintype Y] (e : X ↪ Z)
    (V : Matrix Z Y ℂ) :
    ‖(pointColumns e)ᴴ * V‖ ≤ ‖V‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),HS.sq_entries,HS.sq_entries]
  simp only [pointColumns_row]
  let g := fun z => ∑ j, ‖V z j‖^2
  change ∑ x, g (e x) ≤ ∑ z, g z
  rw [← sum_image e.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _

theorem restricted_opBound {X : Type} [Fintype X] (e : X ↪ Z)
    {M : Matrix Z Z ℂ} {B : Matrix X X ℂ}
    (hm : OpBound M 1) (h : (pointColumns e)ᴴ * M = B * (pointColumns e)ᴴ) :
    OpBound B 1 := by
  intro V
  have hh := (restricted_norm e _).trans (bound_columns hm (pointColumns e * V))
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,← Matrix.mul_assoc (pointColumns e)ᴴ,
    pointColumns_isometry e.injective,Matrix.one_mul,columns_norm] at hh
  rw [one_mul]
  exact hh

def ambientBlocks (e : ∀ i, X i ↪ Z) (f : ∀ i, Y i ↪ Z)
    (W : ∀ i, Matrix (Y i) (X i) ℂ) : Matrix Z Z ℂ :=
  ∑ i, pointColumns (f i) * W i * (pointColumns (e i))ᴴ

theorem ambient_contraction (he : Halo.Separate e) (B : ∀ i, Matrix (X i) (X i) ℂ)
    (h : ∀ i, OpBound (B i) 1) :
    OpBound (ambientBlocks e e B) 1 := by
  intro V
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [ambientBlocks,Matrix.sum_mul,Matrix.mul_assoc]
  rw [sum_columns_norm he]
  refine le_trans ?_ (rows_bound he V)
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (bound_columns (h i) _) 2

theorem ambient_left (he : Halo.Separate e) (B : ∀ i, Matrix (X i) (X i) ℂ) (j : I) :
    ambientBlocks e e B * pointColumns (e j) = pointColumns (e j) * B j := by
  rw [ambientBlocks,Matrix.sum_mul,sum_eq_single_of_mem j (mem_univ _)]
  · rw [Matrix.mul_assoc,pointColumns_isometry (e j).injective,Matrix.mul_one]
  · intro i _ hij
    rw [Matrix.mul_assoc,pointColumns_orthogonal (he i j hij), Matrix.mul_zero]

theorem ambient_exact (hf : Halo.Separate f)
    {M : Matrix Z Z ℂ} {B : ∀ i, Matrix (X i) (X i) ℂ}
    {D : ∀ i, Matrix (Y i) (Y i) ℂ}
    {W : ∀ i, Matrix (Y i) (X i) ℂ}
    (h : ∀ i, (pointColumns (e i))ᴴ * M = B i * (pointColumns (e i))ᴴ)
    (hw : ∀ i, W i * B i = D i * W i) :
    ambientBlocks e f W * M = ambientBlocks f f D * ambientBlocks e f W := by
  rw [show ambientBlocks e f W = ∑ i, pointColumns (f i) * W i * (pointColumns (e i))ᴴ from rfl,
    Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc (ambientBlocks f f D),← Matrix.mul_assoc (ambientBlocks f f D),
    ambient_left hf D,Matrix.mul_assoc,h,← Matrix.mul_assoc,Matrix.mul_assoc (pointColumns (f i)),
    hw,← Matrix.mul_assoc]

end LinearTest.Path
