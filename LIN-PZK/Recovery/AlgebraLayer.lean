import LinearTest.CheegerLayer

/-! # A finite interval coarea estimate for boundary energies

The clipped linear function takes values from zero at one third to
one at two thirds. Weighted rounding on its finite image gives an
exact quadrature formula. No spectral separation is required. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Finset Schmidt

def clip (x : ℝ) := min 1 (max 0 (3*x-1))

theorem clip_mem (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem clip_left {x : ℝ} (h : 0 < clip x) : 1/3 ≤ x := by
  by_contra! h'
  simp [clip,max_eq_left (show 3*x-1 ≤ 0 by linarith)] at h

theorem clip_right {x : ℝ} (h : clip x < 1) : x ≤ 2/3 := by
  by_contra! h'
  have he : 1 ≤ max 0 (3*x-1) := le_trans (by linarith : 1 ≤ 3*x-1) (le_max_right _ _)
  rw [clip,min_eq_left he] at h
  exact lt_irrefl _ h

theorem clip_lip (x y : ℝ) : |clip x - clip y| ≤ 3 * |x-y| := by
  have hi (x y : ℝ) : clip x ≤ clip y + 3 * |x-y| := by
    have hn : 0 ≤ 3 * |x-y| := by positivity
    have hb : max 0 (3*x-1) ≤ max 0 (3*y-1) + 3 * |x-y| := by
      apply max_le
      · exact add_nonneg (le_max_left _ _) hn
      · linarith only [le_max_right (0:ℝ) (3*y-1),le_abs_self (x-y)]
    unfold clip
    rcases le_total 1 (max 0 (3*y-1)) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hn)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hb
  have h := hi y x
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith,by linarith [hi x y]⟩

theorem clip_young {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    a * |clip x - clip y| ≤ 36 * (x-y)^2 + a^2/4 * (x+y) := by
  by_cases hxy : clip x = clip y
  · rw [hxy,sub_self,abs_zero,mul_zero]
    positivity
  have hs : 1/3 ≤ x+y := by
    rcases lt_or_gt_of_ne hxy with h|h
    · exact (clip_left (lt_of_le_of_lt (clip_mem x).1 h)).trans (le_add_of_nonneg_left hx)
    · exact (clip_left (lt_of_le_of_lt (clip_mem y).1 h)).trans (le_add_of_nonneg_right hy)
  refine (mul_le_mul_of_nonneg_left (clip_lip x y) ha).trans ?_
  nlinarith only [sq_nonneg (6 * |x-y| - a / 4),sq_abs (x-y),
    mul_le_mul_of_nonneg_left hs (sq_nonneg a),sq_nonneg a]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def roundSet (t : ι → ℝ) (s : ℝ) := univ.filter fun i => s ≤ clip (t i)

def form (M : ι → ι → ℝ) (t : ι → ℝ) :=
    (∑ i, ∑ j, M i j * (t i - t j)^2) / 2

def ind (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else 0

theorem layer (M : ι → ι → ℝ) (t : ι → ℝ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      2 * form M (ind (roundSet t s)) ≤ ∑ i, ∑ j, M i j * |clip (t i) - clip (t j)| := by
  let S := insert (1:ℝ) (univ.image fun i => clip (t i))
  have hb : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hh
    · exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact clip_mem _
  obtain ⟨w,hw,h⟩ := spectrum_weights S fun x hx => (hb x hx).1
  have hm (i : ι) : clip (t i) ∈ S :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have h1 : (1 : ℝ) ∈ S := mem_insert_self _ _
  have htotal : ∑ s ∈ S, w s = 1 := by
    refine Eq.trans (sum_congr rfl (fun s hs => ?_)) (h _ h1)
    simp [bit,(hb s hs).2]
  let E (s : ℝ) := 2 * form M (ind (roundSet t s))
  let c := ∑ i, ∑ j, M i j * |clip (t i) - clip (t j)|
  have e (s : ℝ) : E s =
      ∑ i, ∑ j, M i j * (bit s (clip (t i)) - bit s (clip (t j))) ^ 2 := by
    simp only [E,form,ind,roundSet,mem_filter,mem_univ,true_and,bit]
    ring
  have hc : ∑ s ∈ S, w s * E s = c := by
    simp only [e,mul_sum,c]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← cut_difference h (hm i) (hm j),mul_sum]
    exact sum_congr rfl fun s _ => mul_left_comm _ _ _
  by_contra! hbad
  obtain ⟨s,hs,hpos⟩ : ∃ s ∈ S, 0 < w s := by
    by_contra! hn
    exact not_le.mpr zero_lt_one (htotal.symm.le.trans (sum_nonpos hn))
  have hlt : ∑ s ∈ S, w s * c < ∑ s ∈ S, w s * E s := by
    refine sum_lt_sum (fun j hj => ?_) ⟨s,hs,?_⟩
    · rcases (hw j hj).1.eq_or_lt with h0|hp
      · rw [← h0,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left
          (hbad j (hp.trans_le (hw j hj).2) (hb j hj).2).le hp.le
    · exact mul_lt_mul_of_pos_left
        (hbad s (hpos.trans_le (hw s hs).2) (hb s hs).2) hpos
  rw [← sum_mul,htotal,one_mul,hc] at hlt
  exact lt_irrefl _ hlt

theorem layer_bound {M : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) (hr : ∀ i, ∑ j, M i j = 1)
    {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      a * form M (ind (roundSet t s)) ≤ 36 * form M t + a^2/4 * ∑ i, t i := by
  obtain ⟨s,h1,h2,h⟩ := layer M t
  refine ⟨s,h1,h2,?_⟩
  have hw : a * (2 * form M (ind (roundSet t s))) ≤
      36 * (∑ i, ∑ j, M i j * (t i - t j)^2) +
      a^2/4 * (∑ i, ∑ j, M i j * (t i + t j)) := by
    refine (mul_le_mul_of_nonneg_left h ha.le).trans ?_
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_left_comm a, mul_left_comm 36, mul_left_comm (a^2/4), ← mul_add]
    exact mul_le_mul_of_nonneg_left (clip_young (ht i) (ht j) ha.le) (hm i j)
  rw [Cheeger.marginals hs hr] at hw
  unfold form at *
  linarith only [hw]

end LinearTest.Internal.Improvement
