import Recovery.AlgebraPartition

/-! # Unitaries reducing the corrected projection partition, ALT §4.3 -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix
variable {n I J : Type} [Fintype n] [DecidableEq n]
  [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
  {E : I → Matrix n n ℂ}

theorem reduce_family (u : J → unitaryGroup n ℂ)
    (he : ∀ i, Projection (E i)) (ho : ∀ i j, i ≠ j → E i * E j = 0) :
    ∃ v : J → unitaryGroup n ℂ, (∀ j i, Commute (v j).val (E i)) ∧
      (∀ j, Commute (v j).val (1-∑ i, E i)) ∧
      defect u v 1 ≤ 2 * totalDefect u E := by
  let P : Option I → Matrix n n ℂ := fun i => i.elim (1-∑ i, E i) E
  have hs := sum_partition he ho
  have hp : ∀ i, Projection (P i)
    | none => hs.sub Projection.one (Matrix.mul_one _)
    | some i => he i
  have horth : ∀ i j, i ≠ j → P i * P j = 0 := by
    rintro (_|i) (_|j) h
    · exact False.elim (h rfl)
    · change (1-∑ i, E i)*E j = 0
      rw [Matrix.sub_mul,Matrix.one_mul,(he j).reverse hs (part_sum he ho j),sub_self]
    · change E i*(1-∑ i, E i) = 0
      rw [Matrix.mul_sub,Matrix.mul_one,part_sum he ho,sub_self]
    · exact ho i j (fun hij => h (congrArg some hij))
  have hu : ∑ i, P i = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  obtain ⟨v,hv,hd⟩ := edit_partition u hp horth hu
  refine ⟨v,fun j i => hv j (some i),fun j => hv j none,hd.trans ?_⟩
  rw [totalDefect,Fintype.sum_option,two_mul]
  exact add_le_add (complement_defect u he ho) le_rfl

end LinearTest.Internal.Improvement
