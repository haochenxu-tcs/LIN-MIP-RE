import Advance.UnitData

/-! Orthogonal support calculations for the corrected matrix units. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {E : I → Matrix n n ℂ} {t : Finset I}
  {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δ : ℝ}
  {R : I → I → Prop} {W : I → I → Matrix n n ℂ}

namespace InexactUnits
variable (h : InexactUnits E t H δ R W)
  (ho : ∀ i j, i ≠ j → E i * E j = 0)

include h in
theorem support_left (i j : I) : W i i * W i j = W i j := by
  by_cases hij : R i j
  · exact h.mul i i j (h.refl i (h.retain i j hij).1) hij
  · rw [h.zero i j hij,Matrix.mul_zero]

include h in
theorem support_right (i j : I) : W i j * W j j = W i j := by
  by_cases hij : R i j
  · exact h.mul i j j hij (h.refl j (h.retain i j hij).2)
  · rw [h.zero i j hij,Matrix.zero_mul]

include h in
theorem diag_proj (i : I) : Projection (W i i) := ⟨h.adj i i,h.support_left i i⟩

include h ho in
theorem orth (i j k l : I) (hne : j ≠ k) : W i j * W k l = 0 := by
  calc
    _ = (W i j * E j) * (E k * W k l) := by rw [h.right,h.left]
    _ = 0 := by rw [Matrix.mul_assoc (W i j),← Matrix.mul_assoc (E j),ho j k hne,
      Matrix.zero_mul,Matrix.mul_zero]

include h ho in
theorem diag_disjoint (i j : I) (hne : i ≠ j) : W i i * W j j = 0 :=
  h.orth ho i i j j hne

include h ho in
theorem total_proj : Projection (∑ i, W i i) := by
  classical
  exact sum_partition h.diag_proj (h.diag_disjoint ho)

include h ho in
theorem cut_left (i : I) : E i * (∑ k, W k k) = W i i := by
  classical
  rw [Matrix.mul_sum,sum_eq_single i,h.left]
  · intro j _ hji
    have he : E i * (E j * W j j) = 0 := by
      rw [← Matrix.mul_assoc,ho i j hji.symm,Matrix.zero_mul]
    rwa [h.left] at he
  · exact fun hi => False.elim (hi (mem_univ _))

include h ho in
theorem cut_right (i : I) : (∑ k, W k k) * E i = W i i := by
  classical
  rw [Matrix.sum_mul,sum_eq_single i,h.right]
  · intro j _ hji
    have he : W j j * E j * E i = 0 := by
      rw [Matrix.mul_assoc,ho j i hji,Matrix.mul_zero]
    rwa [h.right] at he
  · exact fun hi => False.elim (hi (mem_univ _))

include h in
theorem discarded (i : I) (hi : i ∉ t) : W i i = 0 :=
  h.zero i i (fun hr => hi (h.retain i i hr).1)

include h in
theorem active_sub_right (i j : I) (he : ∀ i, Projection (E i)) :
    (W i j)ᴴ * E i = (W i j)ᴴ := by
  simpa only [conjTranspose_mul,(he i).herm] using congrArg conjTranspose (h.left i j)

end InexactUnits

end LinearTest.Internal.Improvement
