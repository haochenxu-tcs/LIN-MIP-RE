import Advance.UnitCorner

/-! The span of the units and the identity is a unital star subalgebra.
Including the identity also includes the residual projection. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {E : I → Matrix n n ℂ} {t : Finset I}
  {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δ : ℝ}
  {R : I → I → Prop} {W : I → I → Matrix n n ℂ}


def unitSet (W : I → I → Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {A | A = 1 ∨ ∃ i j, A = W i j}

def unitSpan (W : I → I → Matrix n n ℂ) :=
  Submodule.span ℂ (unitSet W)

omit [Fintype n] [Fintype I] in
theorem unitSpan_one (W : I → I → Matrix n n ℂ) : 1 ∈ unitSpan W :=
  Submodule.subset_span (show (1 : Matrix n n ℂ) ∈ unitSet W from Or.inl rfl)

omit [Fintype n] [Fintype I] in
theorem unitSpan_entry (W : I → I → Matrix n n ℂ) (i j : I) : W i j ∈ unitSpan W :=
  Submodule.subset_span (show W i j ∈ unitSet W from Or.inr ⟨i,j,rfl⟩)

namespace InexactUnits
variable (h : InexactUnits E t H δ R W)
  (ho : ∀ i j, i ≠ j → E i * E j = 0)

include h ho in
theorem unit_product (i j k l : I) : W i j * W k l ∈ unitSpan W := by
  by_cases hjk : j=k
  · subst k
    by_cases hij : R i j
    · by_cases hjl : R j l
      · rw [h.mul _ _ _ hij hjl];exact unitSpan_entry _ _ _
      · rw [h.zero _ _ hjl,Matrix.mul_zero];exact Submodule.zero_mem _
    · rw [h.zero _ _ hij,Matrix.zero_mul];exact Submodule.zero_mem _
  · rw [h.orth ho i j k l hjk];exact Submodule.zero_mem _

include h ho in
theorem span_mul {A B : Matrix n n ℂ} (ha : A ∈ unitSpan W) (hb : B ∈ unitSpan W) :
    A * B ∈ unitSpan W := by
  unfold unitSpan at ha hb
  refine Submodule.span_induction₂ (p:=fun X Y _ _ => X*Y ∈ unitSpan W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · intro X Y hx hy
    rcases hx with rfl|⟨i,j,rfl⟩
    · rw [Matrix.one_mul];exact Submodule.subset_span hy
    rcases hy with rfl|⟨k,l,rfl⟩
    · rw [Matrix.mul_one];exact unitSpan_entry _ _ _
    exact h.unit_product ho i j k l
  · intro Y _;rw [Matrix.zero_mul];exact Submodule.zero_mem _
  · intro X _;rw [Matrix.mul_zero];exact Submodule.zero_mem _
  · intro X Y Z _ _ _ hX hY
    rw [Matrix.add_mul];exact Submodule.add_mem _ hX hY
  · intro X Y Z _ _ _ hY hZ
    rw [Matrix.mul_add];exact Submodule.add_mem _ hY hZ
  · intro a X Y _ _ hX
    rw [Matrix.smul_mul];exact Submodule.smul_mem _ _ hX
  · intro a X Y _ _ hY
    rw [Matrix.mul_smul];exact Submodule.smul_mem _ _ hY

def algebra (h : InexactUnits E t H δ R W) (ho : ∀ i j, i ≠ j → E i * E j = 0) :
    Subalgebra ℂ (Matrix n n ℂ) where
  carrier := unitSpan W
  mul_mem' := fun ha hb => h.span_mul ho ha hb
  add_mem' := fun ha hb => (unitSpan W).add_mem ha hb
  zero_mem' := (unitSpan W).zero_mem
  one_mem' := unitSpan_one W
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (unitSpan W).smul_mem _ (unitSpan_one W)

theorem closed : starClosed (h.algebra ho) := by
  intro X hx
  change Xᴴ ∈ unitSpan W
  change X ∈ Submodule.span ℂ (unitSet W) at hx
  induction hx using Submodule.span_induction with
  | mem A ha =>
    rcases ha with rfl|⟨i,j,rfl⟩
    · rw [conjTranspose_one];exact unitSpan_one _
    · rw [h.adj];exact unitSpan_entry _ _ _
  | zero => rw [conjTranspose_zero];exact Submodule.zero_mem _
  | add X Y _ _ hX hY =>
    rw [conjTranspose_add];exact Submodule.add_mem _ hX hY
  | smul a X _ hX =>
    rw [conjTranspose_smul];exact Submodule.smul_mem _ _ hX

theorem unit_mem (i j : I) : W i j ∈ h.algebra ho := unitSpan_entry W i j

end InexactUnits

end LinearTest.Internal.Improvement
