import LinearTest.CheegerLayer
import Mathlib.Tactic.FieldSimp

/-!
# Symmetric Cheeger bound for a finite stochastic matrix (P L.1)

The upper and lower tails about a median use the same cut inequality,
including in the presence of repeated coordinates. Passing from the median
to the mean yields the exact coefficient b²/2.
-/
noncomputable section
namespace LinearTest.Cheeger
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {M : ι → ι → ℝ} {b : ℝ}

/-- A median selected among the coordinates. -/
theorem median (t : ι → ℝ) :
    ∃ a : ℝ, 2 * (univ.filter fun i => a < t i).card ≤ Fintype.card ι ∧
      2 * (univ.filter fun i => t i < a).card ≤ Fintype.card ι := by
  let U (a : ℝ) := univ.filter fun i => a < t i
  let G := univ.filter fun j => 2 * (U (t j)).card ≤ Fintype.card ι
  have hG : G.Nonempty := by
    obtain ⟨i,hi,hm⟩ := exists_max_image univ t univ_nonempty
    have hem : U (t i) = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro j hj
      exact not_lt_of_ge (hm j (mem_univ _)) (mem_filter.mp hj).2
    exact ⟨i, mem_filter.mpr ⟨hi, by simp [hem]⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image G t hG
  refine ⟨t i, (mem_filter.mp hi).2, ?_⟩
  let L := univ.filter fun j => t j < t i
  change 2 * L.card ≤ Fintype.card ι
  apply le_of_not_gt
  intro hbig
  have hL : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j,hj,hmax⟩ := exists_max_image L t hL
  have hsub : U (t j) ⊆ Lᶜ := by
    intro k hk
    exact mem_compl.mpr fun h => not_lt_of_ge (hmax k h) (mem_filter.mp hk).2
  have hu := card_le_card hsub
  rw [card_compl] at hu
  have hjG : j ∈ G := mem_filter.mpr ⟨mem_univ _, by omega⟩
  exact not_lt_of_ge (hmin j hjG) (mem_filter.mp hj).2

private theorem split_sq (x a : ℝ) :
    (x-a)^2 = (max (x-a) 0)^2 + (max (a-x) 0)^2 := by
  rcases le_total x a with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring

private theorem split_diff (x y a : ℝ) :
    (max (x-a) 0 - max (y-a) 0)^2 + (max (a-x) 0 - max (a-y) 0)^2 ≤ (x-y)^2 := by
  rcases le_total x a with hx | hx <;> rcases le_total y a with hy | hy
  · rw [max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr hy),
      max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hy)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr hx),max_eq_left (sub_nonneg.mpr hy),
      max_eq_left (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr hy)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr hy),
      max_eq_right (sub_nonpos.mpr hx),max_eq_left (sub_nonneg.mpr hy)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hy),
      max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr hy)]
    exact le_of_eq (by ring)

omit [DecidableEq ι] [Nonempty ι] in
private theorem sum_square (t : ι → ℝ) (a : ℝ) :
    (∑ i, (t i - a)^2) =
      (∑ i, t i ^ 2) - 2 * (∑ i, t i) * a + Fintype.card ι * a ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem scalar_variance (t : ι → ℝ) :
    (∑ i, (t i - (∑ j, t j) / Fintype.card ι)^2) =
      (∑ i, t i ^ 2) - (∑ i, t i)^2 / Fintype.card ι := by
  have hp : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_square]
  field_simp
  ring

omit [DecidableEq ι] in
theorem mean_min (t : ι → ℝ) (a : ℝ) :
    (∑ i, (t i - (∑ j, t j) / Fintype.card ι)^2) ≤ ∑ i, (t i - a)^2 := by
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [scalar_variance, sum_square]
  have hid : 0 ≤ (∑ i, t i)^2 / Fintype.card ι - 2 * (∑ i, t i) * a +
      Fintype.card ι * a ^ 2 := by
    have he : (∑ i, t i)^2 / Fintype.card ι - 2 * (∑ i, t i) * a +
        Fintype.card ι * a ^ 2 =
        ((∑ i, t i) - Fintype.card ι * a)^2 / Fintype.card ι := by
      field_simp
      ring
    rw [he]
    exact div_nonneg (sq_nonneg _) hp.le
  linarith only [hid]

theorem scalar (hb : 0 < b) (hpos : ∀ i j, 0 ≤ M i j)
    (hsym : ∀ i j, M i j = M j i) (hrow : ∀ i, ∑ j, M i j = 1)
    (hcut : ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
      b * S.card ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j) (t : ι → ℝ) :
    b^2 / 2 * (∑ i, (t i - (∑ j, t j) / Fintype.card ι)^2) ≤
      (∑ i, ∑ j, M i j * (t i - t j)^2) / 2 := by
  obtain ⟨a,ha,ha'⟩ := median t
  let u (i : ι) := max (t i - a) 0
  let v (i : ι) := max (a - t i) 0
  have hu := small_support hb hpos hsym hrow hcut u (fun _ => le_max_right _ _)
    (by simpa only [u, lt_max_iff, lt_self_iff_false, or_false, sub_pos] using ha)
  have hv := small_support hb hpos hsym hrow hcut v (fun _ => le_max_right _ _)
    (by simpa only [v, lt_max_iff, lt_self_iff_false, or_false, sub_pos] using ha')
  have hsplit : (∑ i, (t i - a)^2) = (∑ i, u i ^ 2) + ∑ i, v i ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => split_sq (t i) a
  have he : b ^ 2 * (∑ i, (t i - a)^2) ≤ ∑ i, ∑ j, M i j * (t i - t j)^2 := by
    rw [hsplit, mul_add]
    refine (add_le_add hu hv).trans ?_
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (split_diff _ _ _) (hpos i j)
  have hm := mul_le_mul_of_nonneg_left (mean_min t a) (sq_nonneg b)
  linarith only [hm,he]

omit [DecidableEq ι] [Nonempty ι] in
theorem scalar_energy (hsym : ∀ i j, M i j = M j i) (hrow : ∀ i, ∑ j, M i j = 1) (t : ι → ℝ) :
    (∑ i, ∑ j, M i j * (t i - t j)^2) / 2 =
      ∑ i, t i * (t i - ∑ j, M i j * t j) := by
  calc
    _ = ((∑ i, ∑ j, M i j * (t i ^ 2 + t j ^ 2)) -
        2 * (∑ i, t i * ∑ j, M i j * t j)) / 2 := by
      simp only [mul_sum, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [marginals hsym hrow (fun i => t i ^ 2)]
      simp only [mul_sub, sum_sub_distrib, ← sq]
      ring

theorem scalar_form (hb : 0 < b) (hpos : ∀ i j, 0 ≤ M i j)
    (hsym : ∀ i j, M i j = M j i) (hrow : ∀ i, ∑ j, M i j = 1)
    (hcut : ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
      b * S.card ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j) (t : ι → ℝ) :
    b ^ 2 / 2 * ((∑ i, t i^2) - (∑ i, t i)^2 / Fintype.card ι) ≤
      ∑ i, t i * (t i - ∑ j, M i j * t j) := by
  rw [← scalar_variance, ← scalar_energy hsym hrow]
  exact scalar hb hpos hsym hrow hcut t

end LinearTest.Cheeger
