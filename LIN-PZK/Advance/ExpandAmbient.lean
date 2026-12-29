import Advance.ExpandCore
import Advance.ExpandEdits

/-! # Additive expansion on an enlargement with o(1) edited generator arrows -/
noncomputable section
namespace LinearTest.Expand.Core
open Filter Hamming ExpanderMass Decomp Equiv Finset
open scoped Classical Topology BigOperators

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (e : X ↪ Y)

def ratio (X Y : Type) [Fintype X] [Fintype Y] : ℝ :=
  (Fintype.card Y : ℝ) / Fintype.card X

omit [Nonempty Y] in
include e in
theorem ratio_ge : 1 ≤ ratio X Y := by
  apply (one_le_div (by positivity : (0:ℝ) < Fintype.card X)).mpr
  exact_mod_cast Fintype.card_le_of_injective e e.injective

omit [Nonempty X] in
theorem old_upper (A : Set Y) :
    density (e ⁻¹' A) ≤ ratio X Y * density A := by
  have he : (points (e ⁻¹' A)).card ≤ (points A).card := by
    apply card_le_card_of_injOn e
    · exact fun x hx => mem_points.mpr (show x ∈ e ⁻¹' A from mem_points.mp hx)
    · exact e.injective.injOn
  rw [density,ratio,density,div_mul_eq_mul_div,mul_div_cancel₀ _ (by positivity)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)

theorem old_lower (A : Set Y) :
    ratio X Y * density A - (ratio X Y-1) ≤ density (e ⁻¹' A) := by
  have hc := old_upper e Aᶜ
  rw [Set.preimage_compl,density_compl,density_compl] at hc
  linarith

theorem old_to_new (A : Set Y) :
    density A ≤ density (e ⁻¹' A) + (ratio X Y-1) := by
  have hu := mul_le_mul_of_nonneg_right (ratio_ge e) (density_nonneg A)
  linarith only [hu,old_lower e A]

theorem expansion (s : I → Perm X) (t : I → Perm Y) {h : ℝ}
    (hh : 0 < h) (hs : Expands s h) :
    Approx t h (((∑ i, cost e (s i) (t i)) + h*(ratio X Y-1)) / ratio X Y) := by
  intro S
  have hr := ratio_ge e
  have hr' : 0 < ratio X Y := lt_of_lt_of_le one_pos hr
  have hcut : cut s (e ⁻¹' S) ≤ (∑ i, cost e (s i) (t i)) + ratio X Y * cut t S := by
    rw [cut,cut,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    refine (density_union_bound ?_).trans (add_le_add le_rfl (old_upper e (boundary (t i) S)))
    intro x hx
    apply or_iff_not_imp_left.mpr
    intro he
    exact ⟨hx.1,by change t i (e x) ∉ S;rw [not_not.mp he]; exact hx.2⟩
  have hmin : ratio X Y * min (density S) (1-density S) - (ratio X Y-1) ≤
      min (density (e ⁻¹' S)) (1-density (e ⁻¹' S)) := by
    refine le_min ?_ ?_
    · exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hr'.le) _).trans (old_lower e S)
    · have ht := old_lower e Sᶜ
      rw [Set.preimage_compl,density_compl,density_compl] at ht
      exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hr'.le) _).trans ht
  have hbase := (mul_le_mul_of_nonneg_left hmin hh.le).trans ((hs _).trans hcut)
  rw [← sub_le_iff_le_add',le_div_iff₀ hr']
  linarith only [hbase]

omit [Nonempty Y] in
theorem no_cross {B : Set Y} (s : I → Perm Y)
    (hs : ∀ i x, x ∈ B → s i x ∈ B) : cut s B = 0 := by
  have he (i) : boundary (s i) B = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (fun ⟨x,hx⟩ => hx.2 (hs i x hx.1))
  simp [cut,he,density,points]

omit [Nonempty Y] [Fintype Y] in
theorem preserve_locus {A : Type} [Group A] (W : A →* Perm Y) (t : Perm Y)
    (ht : ∀ a x, t (W a x) = W a (t x)) (x : Y) :
    x ∈ locus W ↔ t x ∈ locus W := by
  constructor
  · exact fun hx a ha => hx a (t.injective ((ht a x).trans ha))
  · exact fun hx a ha => hx a (by rw [← ht,ha])

end LinearTest.Expand.Core
