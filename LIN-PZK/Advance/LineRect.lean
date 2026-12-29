import Advance.UnitShift
import LinearTest.CenterEquivalence
import Recovery.MassFree

/-! # Rectangular matrix estimates and permutation intertwiners -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem bound_columns {A : Matrix X X ℂ} (ha : OpBound A 1) (T : Matrix X Y ℂ) :
    ‖A*T‖ ≤ ‖T‖ := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),HS.sq_entries,HS.sq_entries]
    simp
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),HS.sq_entries,HS.sq_entries,
    sum_comm, sum_comm (f:=fun i j => ‖T i j‖^2)]
  refine sum_le_sum fun j _ => ?_
  let V : Matrix X X ℂ := Matrix.of fun x _ => T x j
  have hh := ha V
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),HS.sq_entries,HS.sq_entries] at hh
  have hv (i k : X) : (A * V) i k = (A * T) i j := rfl
  simp only [hv,V,Matrix.of_apply,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at hh
  exact (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ) < Fintype.card X)).mp hh

theorem bound_rows {A : Matrix X X ℂ} (ha : OpBound A 1) (T : Matrix Y X ℂ) :
    ‖T*A‖ ≤ ‖T‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose,conjTranspose_mul]
  exact (bound_columns ha.adjoint Tᴴ).trans_eq (Matrix.frobenius_norm_conjTranspose _)

omit [Fintype X] [Fintype Z] in
theorem pointColumns_mul (f : X → Y) (g : Y → Z) :
    pointColumns g * pointColumns f = pointColumns (g ∘ f) := by
  ext z x
  simp only [Matrix.mul_apply,pointColumns,Matrix.of_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true,Function.comp_apply]

omit [Fintype X] [Fintype Z] in
theorem pointColumns_row (f : X → Y) (T : Matrix Y Z ℂ) (x : X) (z : Z) :
    ((pointColumns f)ᴴ*T) x z = T (f x) z := by
  simp [Matrix.mul_apply,pointColumns,ite_mul]

theorem pointColumns_isometry [DecidableEq X] {f : X → Y} (hf : Function.Injective f) :
    (pointColumns f)ᴴ * pointColumns f = 1 := by
  ext i j
  rw [pointColumns_row,Matrix.one_apply]
  simp [pointColumns,hf.eq_iff]

omit [Fintype X] in
theorem pointColumns_adjoint (u : Perm X) :
    (pointColumns u)ᴴ = pointColumns ⇑(u⁻¹) := by
    ext i j
    by_cases he : j = u i
    · simp [pointColumns,he]
    · have he' : i ≠ u⁻¹ j := fun h => he (by rw [h,Perm.apply_inv_self])
      simp [pointColumns,he,he']

theorem pointColumns_unitary [DecidableEq X] (u : Perm X) :
    pointColumns u ∈ unitaryGroup X ℂ := by
  have h := pointColumns_adjoint u
  refine ⟨pointColumns_isometry u.injective,?_⟩
  rw [Matrix.star_eq_conjTranspose,h,pointColumns_mul]
  ext i j
  simp [pointColumns,Matrix.one_apply]

end LinearTest.Path
