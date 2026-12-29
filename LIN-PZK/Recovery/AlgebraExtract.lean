import Recovery.AlgebraSum
import Recovery.AlgebraCut

/-! # Unstacking an edited isometry into the individual blocks -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I J n m : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype J] {q : I → Matrix m m ℂ}
  {B : I → Matrix m n ℂ}

def initialProj (V : I → Matrix m m ℂ) (i : I) := (V i)ᴴ*V i

structure Orthogonalizes (q V : I → Matrix m m ℂ) : Prop where
  initial : ∀ i, Projection (initialProj V i)
  target : ∀ i, Projection (V i * (V i)ᴴ)
  sub : ∀ i, V i * (V i)ᴴ * q i = V i * (V i)ᴴ
  orthogonal : ∀ i j, i ≠ j → initialProj V i * initialProj V j = 0
  total : Projection (∑ i, initialProj V i)

theorem StackMaps.extract (h : StackMaps q B) (hq : ∀ i, Projection (q i))
    {Z : Matrix n m ℂ} (hz : Projection (Zᴴ*Z))
    (hc : ∀ i, Commute (Z*Zᴴ) (block B i)) :
    let V := fun i => B i * Z
    Orthogonalizes q V ∧ ∑ i, initialProj V i = Zᴴ*Z := by
  intro V
  have he (i) : initialProj V i = Zᴴ * block B i * Z := by
    simp only [initialProj,V,block,conjTranspose_mul,Matrix.mul_assoc]
  have hm (i j : I) :
      initialProj V i * initialProj V j = Zᴴ*(block B i * block B j)*Z := by
    rw [he,he,Matrix.mul_assoc,← Matrix.mul_assoc Z,← Matrix.mul_assoc Z,
      (hc j).eq,Matrix.mul_assoc (block B j),partial_right hz]
    simp only [Matrix.mul_assoc]
  have hp (i) : Projection (initialProj V i) := by
    refine ⟨by rw [initialProj,conjTranspose_mul,conjTranspose_conjTranspose],?_⟩
    rw [hm,(h.initial hq i).square,he]
  have hs : ∑ i, initialProj V i = Zᴴ*Z := by
    simp only [he,block]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,h.partition,Matrix.mul_one]
  refine ⟨⟨hp,fun i => range_proj (hp i),?_,?_,by rw [hs];exact hz⟩,hs⟩
  · intro i
    have hl : q i * V i=V i := by unfold V;rw [← Matrix.mul_assoc,h.full hq]
    have hr : (V i)ᴴ * q i=(V i)ᴴ := by
      simpa only [conjTranspose_mul,(hq i).herm] using congrArg conjTranspose hl
    rw [Matrix.mul_assoc,hr]
  · intro i j hij
    rw [hm,h.disjoint _ _ hij,Matrix.mul_zero,Matrix.zero_mul]

theorem Orthogonalizes.initial_energy {V : I → Matrix m m ℂ}
    (h : Orthogonalizes q V) (u : J → unitaryGroup m ℂ) :
    (∑ i, defect u u (initialProj V i)) ≤ 4 * ∑ i, defect u u (V i) := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hv : (1-(V i)ᴴ*V i).PosSemidef :=
    ((h.initial i).sub Projection.one (Matrix.mul_one _)).pos
  rw [defect,defect,← mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
    gram_movement hv (u j) (u j)) (by positivity)

theorem positive_sum (hq : ∀ i, Projection (q i)) : (∑ i, q i).PosSemidef := by
  classical
  suffices h : ∀ S : Finset I, (∑ i ∈ S, q i).PosSemidef from h univ
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact PosSemidef.zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (hq i).pos.add ih

theorem StackMaps.shortfall_eq (h : StackMaps q B) (hq : ∀ i, Projection (q i)) :
    shortfall (columnMap B) = deficiency (positive_sum hq) := by
  have congrD {A C : Matrix m m ℂ} (ha : A.PosSemidef) (hc : C.PosSemidef)
      (he : A=C) : deficiency ha = deficiency hc := by cases he;rfl
  exact congrD _ _ h.gram

end LinearTest.Internal.Improvement
