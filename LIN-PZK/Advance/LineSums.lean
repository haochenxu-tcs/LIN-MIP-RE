import Advance.LineRect
import Advance.AcrossFamily
import Advance.UnitQueries

/-! # Orthogonality of all disjoint matched blocks -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 500000
variable {I X Y Z : Type} [Fintype Z]

theorem pointColumns_orthogonal {e : X ↪ Z} {f : Y ↪ Z}
    (h : Disjoint (Set.range e) (Set.range f)) :
    (pointColumns e)ᴴ * pointColumns f = 0 := by
  ext x y
  rw [pointColumns_row]
  have he : e x ≠ f y := fun he => Set.disjoint_left.mp h ⟨x,he⟩ ⟨y,rfl⟩
  simp [pointColumns,he]

variable [Fintype I] [Fintype X] [Fintype Y]

theorem columns_norm (e : X ↪ Z) (T : Matrix X Y ℂ) : ‖pointColumns e * T‖ = ‖T‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),HS.sq_trace,HS.sq_trace,
    conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pointColumns e)ᴴ,
    pointColumns_isometry e.injective,Matrix.one_mul]

theorem rows_norm (e : X ↪ Z) (T : Matrix Y X ℂ) : ‖T * (pointColumns e)ᴴ‖ = ‖T‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    columns_norm, Matrix.frobenius_norm_conjTranspose]

theorem matrix_pythagoras (M : I → Matrix X Y ℂ)
    (h : ∀ i j, i ≠ j → (M i)ᴴ * M j = 0) :
    ‖∑ i, M i‖^2 = ∑ i, ‖M i‖^2 := by
  simp only [HS.sq_trace,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_eq_single_of_mem i (mem_univ _) fun j _ hj => ?_
  simp [h i j hj.symm,h j i hj]

variable {D : I → Type} [∀ i, Fintype (D i)] {e : ∀ i, D i ↪ Z}

theorem sum_columns_norm (he : Halo.Separate e) (V : ∀ i, Matrix (D i) Y ℂ) :
    ‖∑ i, pointColumns (e i) * V i‖^2 = ∑ i, ‖V i‖^2 := by
  rw [matrix_pythagoras]
  · simp only [columns_norm]
  intro i j hij
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pointColumns (e i))ᴴ,
    pointColumns_orthogonal (he i j hij), Matrix.zero_mul,Matrix.mul_zero]

theorem rows_bound (he : Halo.Separate e) (V : Matrix Z Z ℂ) :
    ∑ i, ‖(pointColumns (e i))ᴴ * V‖^2 ≤ ‖V‖^2 := by
  have hi : Function.Injective (fun p : Σ i, D i => e p.1 p.2) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) ((e i).injective h)
    · exact (Set.disjoint_left.mp (he i j hij) ⟨x,h⟩ ⟨y,rfl⟩).elim
  have hh := disjoint_columns (fun i => ⇑(e i)) hi Vᴴ
  have ha (i : I) : (Vᴴ.submatrix id (e i)) = ((pointColumns (e i))ᴴ * V)ᴴ := by
    ext x y
    rw [conjTranspose_apply,pointColumns_row]
    rfl
  simp only [ha,Matrix.frobenius_norm_conjTranspose] at hh
  exact hh

end LinearTest.Path
