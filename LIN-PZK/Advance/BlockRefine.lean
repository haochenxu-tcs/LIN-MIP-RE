import Advance.BlockPrune

/-! # Completing the retained family by rank-one projections

The remaining space is split before the unitary edit. Its extra cost
is at most its trace, and the half-rank test on a rank-one block only
involves the zero projection. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


theorem projection_boundary_le (hp : Projection P) (w : J → unitaryGroup n ℂ) :
    boundary w P ≤ P.trace.re := by
  have h (j : J) : ‖(w j).val*P-P*(w j).val‖^2 ≤ 4 * P.trace.re := by
    have he := norm_sub_le ((w j).val*P) (P*(w j).val)
    rw [HS.left,HS.right] at he
    rw [← hp.normSq]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2]
  have hs := sum_le_sum (s:=univ) (fun j _ => h j)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  rw [boundary_raw,raw,div_le_iff₀ (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card J)]
  linarith only [hs]

theorem complete_family [DecidableEq I] {Q : I → Matrix n n ℂ} {a : ℝ}
    {w : J → unitaryGroup n ℂ}
    (hq : ∀ i, Projection (Q i)) (ho : ∀ i j, i ≠ j → Q i * Q j = 0)
    (hcut : ∀ i, ∀ X, Projection X → Q i*X=X → 2*X.rank ≤ (Q i).rank →
      a/16 * X.trace.re ≤ compressedBoundary w (Q i) X) :
    ∃ (L : Type) (_ : Fintype L) (E : L → Matrix n n ℂ),
      (∀ i, Projection (E i)) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∑ i, E i) = 1 ∧
      (∑ i, boundary w (E i)) ≤ (∑ i, boundary w (Q i)) + (1-∑ i, Q i).trace.re ∧
      ∀ i, ∀ X, Projection X → E i*X=X → 2*X.rank ≤ (E i).rank →
        a/16 * X.trace.re ≤ compressedBoundary w (E i) X := by
  have hs := sum_partition hq ho
  have hp := hs.sub Projection.one (Matrix.mul_one _)
  obtain ⟨U,S,h⟩ := projection_spectrum hp
  let D := fun i : S => atom U i.val
  have hd (i : S) : Projection (D i) := cut_projection U _
  have ht : ∑ i, D i = 1-∑ i, Q i := by
    rw [h,← atom_sum,Finset.sum_subtype S (fun _ => Iff.rfl)]
  have hl (i : S) : D i * (1-∑ i, Q i) = D i := by
    rw [h]
    exact cut_sub U (singleton_subset_iff.mpr i.property)
  have hz (i : I) (j : S) : Q i * D j = 0 := by
    have he : Q i * (1-∑ i, Q i) = 0 := by
      rw [Matrix.mul_sub,Matrix.mul_one,part_sum hq ho,sub_self]
    calc
      _ = Q i * ((1-∑ i, Q i) * D j) := by rw [(hd j).reverse hp (hl j)]
      _ = 0 := by rw [← Matrix.mul_assoc,he,Matrix.zero_mul]
  let E : I ⊕ S → Matrix n n ℂ := Sum.elim Q D
  refine ⟨I ⊕ S,inferInstance,E,?_,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact hq i
    · exact hd i
  · rintro (i|i) (j|j) hij
    · exact ho i j (fun h => hij (congrArg Sum.inl h))
    · exact hz _ _
    · change D i * Q j=0
      simpa only [conjTranspose_mul,(hd i).herm,(hq j).herm,conjTranspose_zero]
        using congrArg conjTranspose (hz j i)
    · change D i * D j=0
      have hne : i.val ≠ j.val := fun h => hij (congrArg Sum.inr (Subtype.ext h))
      unfold D atom
      rw [cutProj,cutProj,spectral_mul,spectral]
      have hr : (fun k => (if k ∈ ({i.val} : Finset n) then (1:ℂ) else 0) *
              (if k ∈ ({j.val} : Finset n) then 1 else 0)) = fun _ => (0:ℂ) := by
        funext k
        by_cases h : k=i.val <;> simp [h,hne]
      rw [hr,diagonal_zero,Matrix.mul_zero,Matrix.zero_mul]
  · rw [Fintype.sum_sum_type]
    change (∑ i, Q i) + (∑ i, D i) = 1
    rw [ht,add_sub_cancel]
  · rw [Fintype.sum_sum_type]
    apply add_le_add le_rfl
    rw [← ht,trace_sum,Complex.re_sum]
    exact sum_le_sum fun i _ => projection_boundary_le (hd i) w
  · rintro (i|i)
    · exact hcut i
    · intro X hx _ hr
      change 2*X.rank ≤ (atom U i.val).rank at hr
      rw [atom,cut_rank,card_singleton] at hr
      have h0 : X.rank=0 := by omega
      rw [hx.trace_rank,h0,Nat.cast_zero,mul_zero]
      unfold compressedBoundary
      positivity

end LinearTest.Internal.Improvement
