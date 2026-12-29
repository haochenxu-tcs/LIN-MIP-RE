import Recovery.AlgebraOrthogonalize

/-! # Editing the unitary tuple to reduce an orthogonal family

The first estimate in ALT Theorem 4.3, step 3. The family need not
initially sum to the identity. We pay for its complement with the
energies of the original family. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
variable {n I J : Type} [Fintype n] [DecidableEq n]
  [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
  {E : I → Matrix n n ℂ}

theorem edit_partition (u : J → unitaryGroup n ℂ)
    (he : ∀ i, Projection (E i)) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hu : ∑ i, E i = 1) :
    ∃ v : J → unitaryGroup n ℂ, (∀ j i, Commute (v j).val (E i)) ∧
      defect u v 1 ≤ totalDefect u E := by
  have hh (i) : block E i=E i := by rw [block,(he i).herm,(he i).square]
  have h : StackMaps E E := by
    refine ⟨fun i => ?_,fun i j hij => ?_,(sum_congr rfl fun i _ => hh i).trans hu⟩
    · rw [(he i).herm,(he i).square]
    · rw [(he j).herm,ho i j hij]
  have hc : StackMaps.columnMap E = 1 :=
    (sum_congr rfl fun i _ => (he i).herm).trans hu
  obtain ⟨v,hv,hd,_⟩ := h.pass_family he u
  exact ⟨v,fun j i => (hh i) ▸ hv j i,by rwa [hc] at hd⟩

theorem part_sum (he : ∀ i, Projection (E i)) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (i : I) : E i * ∑ j, E j = E i := by
  rw [Matrix.mul_sum,sum_eq_single i,(he i).square]
  · exact fun j _ h => ho i j h.symm
  · exact fun h => False.elim (h (mem_univ _))

theorem sum_partition (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) :
    Projection (∑ i, E i) := by
  refine ⟨?_,?_⟩
  · rw [conjTranspose_sum]
    exact sum_congr rfl fun i _ => (he i).herm
  · rw [Matrix.sum_mul]
    exact sum_congr rfl fun i _ => part_sum he ho i

theorem complement_energy {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : Channel H) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) :
    Cheeger.energy H (1-∑ i, E i) ≤ ∑ i, Cheeger.energy H (E i) := by
  let S := ∑ i, E i
  have hs : Projection S := sum_partition he ho
  have h0 : Cheeger.energy H (1-S)=S.trace.re - (S*H S).trace.re := by
    rw [Cheeger.energy,(hs.sub Projection.one (Matrix.mul_one _)).herm,
      map_sub,h.unital,sub_sub_sub_cancel_left,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,hs.square,trace_sub,trace_sub,trace_sub,h.trace,
      Complex.sub_re,Complex.sub_re,Complex.sub_re]
    ring
  refine h0.le.trans ?_
  have heq : S.trace.re - (S*H S).trace.re =
      ∑ i, ((E i).trace.re - (E i * H S).trace.re) := by
    rw [sum_sub_distrib,← Complex.re_sum,← Complex.re_sum,← trace_sum,
      ← trace_sum,← Matrix.sum_mul]
  rw [heq]
  apply sum_le_sum
  intro i _
  have hi := tr_prod_pos (he i).pos (h.positive _ ((he i).sub hs (part_sum he ho i)).pos)
  rw [map_sub,Matrix.mul_sub,trace_sub,Complex.sub_re] at hi
  rw [Cheeger.energy,(he i).herm,Matrix.mul_sub,(he i).square,trace_sub,Complex.sub_re]
  exact sub_le_sub_left (sub_nonneg.mp hi) _

theorem complement_defect (u : J → unitaryGroup n ℂ)
    (he : ∀ i, Projection (E i)) (ho : ∀ i j, i ≠ j → E i * E j = 0) :
    defect u u (1-∑ i, E i) ≤ totalDefect u E := by
  simp only [totalDefect,defect_raw,← boundary_raw,boundary,← sum_div]
  exact div_le_div_of_nonneg_right (complement_energy (lazy_channel u) he ho)
    (Nat.cast_nonneg _)

end LinearTest.Internal.Improvement
