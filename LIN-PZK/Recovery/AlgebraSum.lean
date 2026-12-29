import Recovery.AlgebraCorner

/-! # Stacking the ranges of a finite projection family -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I n m : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

structure StackMaps (q : I → Matrix m m ℂ) (J : I → Matrix m n ℂ) : Prop where
  range : ∀ i, J i * (J i)ᴴ = q i
  cross : ∀ i j, i ≠ j → J i * (J j)ᴴ = 0
  partition : ∑ i, (J i)ᴴ*J i = 1

section Sigma
variable (L : I → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

def pick (i : I) : Matrix (L i) (Σ j, L j) ℂ :=
  (1 : Matrix (Σ j, L j) (Σ j, L j) ℂ).submatrix (Sigma.mk i) id

theorem pick_range (i : I) : pick L i * (pick L i)ᴴ = 1 := by
  rw [pick,conjTranspose_submatrix,conjTranspose_one,
    ← submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.one_mul]
  ext x y
  simp [Matrix.one_apply]

theorem pick_ne (i j : I) (h : i ≠ j) : pick L i * (pick L j)ᴴ = 0 := by
  rw [pick,pick,conjTranspose_submatrix,conjTranspose_one,
    ← submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.one_mul]
  ext x y
  simp [Matrix.one_apply,h]

theorem pick_total : ∑ i, (pick L i)ᴴ * pick L i = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply,pick,conjTranspose_submatrix,conjTranspose_one,submatrix_apply,
    id_eq]
  have h := Matrix.one_mul (1 : Matrix (Σ j, L j) (Σ j, L j) ℂ)
  have hh := congrArg (fun M => M x y) h
  dsimp only at hh
  rw [Matrix.mul_apply,Fintype.sum_sigma] at hh
  exact hh

end Sigma

theorem stack_maps (q : I → Matrix m m ℂ) (hq : ∀ i, Projection (q i)) :
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (J : I → Matrix m N ℂ),
      StackMaps q J ∧ Fintype.card N = ∑ i, (q i).rank := by
  choose U S h using fun i => projection_spectrum (hq i)
  let L := fun i => ↥(S i)
  let N := Σ i, L i
  let B := fun i => columns (U i) (S i)
  let J := fun i => B i * pick L i
  refine ⟨N,inferInstance,inferInstance,J,⟨?_,?_,?_⟩,?_⟩
  · intro i
    unfold J B
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pick L i),pick_range,
      Matrix.one_mul,columns_final,h]
  · intro i j hij
    unfold J
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pick L i),pick_ne L i j hij,
      Matrix.zero_mul,Matrix.mul_zero]
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) (pick_total L)
    unfold J B
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (columns _ _)ᴴ,
      columns_initial,Matrix.one_mul]
  · unfold N
    rw [Fintype.card_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [h,cut_rank]
    exact Fintype.card_coe _

variable {q : I → Matrix m m ℂ} {J : I → Matrix m n ℂ}

def block (J : I → Matrix m n ℂ) (i : I) := (J i)ᴴ*J i

namespace StackMaps

theorem initial (h : StackMaps q J) (hq : ∀ i, Projection (q i)) (i : I) :
    Projection (block J i) := by
  have hi : Projection (((J i)ᴴ)ᴴ*(J i)ᴴ) := by
    rw [conjTranspose_conjTranspose,h.range];exact hq _
  simpa only [conjTranspose_conjTranspose,block] using range_proj hi

theorem full (h : StackMaps q J) (hq : ∀ i, Projection (q i)) (i : I) :
    q i * J i = J i := by rw [← h.range,partial_right (h.initial hq i)]

theorem disjoint (h : StackMaps q J) (i j : I) (hij : i ≠ j) :
    block J i * block J j = 0 := by
  rw [block,block,Matrix.mul_assoc,← Matrix.mul_assoc (J i),h.cross _ _ hij,
    Matrix.zero_mul,Matrix.mul_zero]

theorem split_norm (h : StackMaps q J) (X : Matrix n m ℂ) :
    ‖X‖^2 = ∑ i, ‖J i * X‖^2 := by
  have he (i : I) : ‖J i * X‖^2 = (Xᴴ * ((J i)ᴴ*J i) * X).trace.re := by
    rw [HS.sq_trace,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [he]
  rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,h.partition,
    Matrix.mul_one,HS.sq_trace]

def columnMap (J : I → Matrix m n ℂ) := ∑ i, (J i)ᴴ

theorem component (h : StackMaps q J) (i : I) : J i * columnMap J=q i := by
  rw [columnMap,Matrix.mul_sum,sum_eq_single i,h.range]
  · exact fun j _ hj => h.cross i j (Ne.symm hj)
  · exact fun hi => False.elim (hi (mem_univ _))

theorem gram (h : StackMaps q J) : (columnMap J)ᴴ * columnMap J = ∑ i, q i := by
  have ht : (columnMap J)ᴴ=∑ i, J i := by simp [columnMap,conjTranspose_sum]
  rw [ht,Matrix.sum_mul]
  exact sum_congr rfl fun i _ => h.component i

end StackMaps
end LinearTest.Internal.Improvement
