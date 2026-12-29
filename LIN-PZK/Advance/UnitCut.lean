import Advance.UnitCorner

/-! Trace losses at the two corners are paid once, independently of the
number of rectangles and the sizes of the equivalence classes. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {E : I → Matrix n n ℂ} {t : Finset I}
  {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δ : ℝ}
  {R : I → I → Prop} {W : I → I → Matrix n n ℂ}


omit [DecidableEq n] [Fintype I] in
theorem retained_left (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) {i : I} (hi : i ∈ t) :
    E i * (∑ j ∈ t, E j)=E i := by
  classical
  rw [Matrix.mul_sum,sum_eq_single i,(he i).square]
  · exact fun j _ h => ho i j h.symm
  · exact fun h => False.elim (h hi)

omit [DecidableEq n] [Fintype I] in
theorem retained_right (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) {i : I} (hi : i ∈ t) :
    (∑ j ∈ t, E j) * E i=E i := by
  classical
  rw [Matrix.sum_mul,sum_eq_single i,(he i).square]
  · exact fun j _ h => ho j i h
  · exact fun h => False.elim (h hi)

omit [DecidableEq n] [Fintype I] in
theorem omitted_left (ho : ∀ i j, i ≠ j → E i * E j = 0) {i : I} (hi : i ∉ t) :
    E i * (∑ j ∈ t, E j)=0 := by
  rw [Matrix.mul_sum]
  exact sum_eq_zero fun j hj => ho i j (fun hij => hi (hij ▸ hj))

omit [DecidableEq n] [Fintype I] in
theorem omitted_right (ho : ∀ i j, i ≠ j → E i * E j = 0) {i : I} (hi : i ∉ t) :
    (∑ j ∈ t, E j) * E i=0 := by
  rw [Matrix.sum_mul]
  exact sum_eq_zero fun j hj => ho j i (fun hji => hi (hji ▸ hj))

omit [DecidableEq n] [Fintype I] in
theorem retained_proj (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (t : Finset I) :
    Projection (∑ i ∈ t, E i) := by
  refine ⟨?_,?_⟩
  · rw [conjTranspose_sum]
    exact sum_congr rfl fun i _ => (he i).herm
  · rw [Matrix.sum_mul]
    exact sum_congr rfl fun _ hi => retained_left he ho hi

theorem unit_cut_bound {P A : Matrix n n ℂ} (hp : Projection P)
    (ha : OpBound A 1) (hl : (1-P).trace.re ≤ δ * Fintype.card n) :
    delta A (P*A*P) ≤ 2 * Real.sqrt δ := by
  have h1 : ‖A - P*A‖ ≤ ‖1-P‖ := by
    have h := ha.right (1-P)
    rwa [Matrix.sub_mul,Matrix.one_mul,one_mul] at h
  have h2 : ‖P*A - P*A*P‖ ≤ ‖1-P‖ := by
    have h := (hp.bound (A*(1-P))).trans (mul_le_mul_of_nonneg_left
      (ha (1-P)) (by norm_num : (0:ℝ) ≤ 1))
    rwa [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,one_mul,one_mul] at h
  have hd := (norm_sub_le_norm_sub_add_norm_sub A (P*A) (P*A*P)).trans (add_le_add h1 h2)
  have hs : ‖1-P‖ ≤ Real.sqrt δ * Real.sqrt (Fintype.card n) := by
    rw [← Real.sqrt_mul' _ (Nat.cast_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    rw [(hp.sub Projection.one (Matrix.mul_one P)).normSq]
    exact hl
  rw [delta]
  exact div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by positivity) (by linarith only [hd,hs])

theorem unit_rectangle_sum (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hs : ∑ i, E i=1) (X : Matrix n n ℂ) :
    ‖X‖^2 = ∑ i, ∑ j, ‖E i*X*E j‖^2 := by
  classical
  have ht : StackMaps E E := by
    refine ⟨fun i => ?_,fun i j hij => ?_,?_⟩
    · rw [(he i).herm,(he i).square]
    · rw [(he j).herm,ho i j hij]
    · simp only [fun i => (he i).herm,fun i => (he i).square,hs]
  rw [ht.split_norm]
  refine sum_congr rfl fun i _ => ?_
  rw [← norm_star_m (E i*X),ht.split_norm]
  refine sum_congr rfl fun j _ => ?_
  rw [← norm_star_m (E i * X * E j),conjTranspose_mul (E i * X) (E j),(he j).herm]

end LinearTest.Internal.Improvement
