import Recovery.AlgebraLayer
import Mathlib.Tactic.FieldSimp

/-! # Coarea estimate using the rank of the support -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Finset

def lit (x : ℝ) : ℝ := if x ≠ 0 then 1 else 0

theorem lit_nonneg (x : ℝ) : 0 ≤ lit x := by unfold lit; split <;> simp

theorem support_young (x y : ℝ) {g : ℝ} (hg : 0 < g) :
    g^4 * |clip (x/(3*g)) - clip (y/(3*g))| ≤
      (x-y)^2 + g^6/4 * (lit x + lit y) := by
  by_cases h : x = y
  · subst y
    rw [sub_self,abs_zero,mul_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
      (add_nonneg (lit_nonneg x) (lit_nonneg x)))
  have hs : 1 ≤ lit x + lit y := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => h (hx.trans hy.symm)
      simp [lit,hx,hy]
    · rw [show lit x = 1 by simp [lit,hx]]
      exact le_add_of_nonneg_right (lit_nonneg y)
  refine (mul_le_mul_of_nonneg_left (clip_lip _ _) (pow_nonneg hg.le 4)).trans ?_
  rw [← sub_div,abs_div,abs_of_pos (show 0 < 3*g by positivity)]
  have he : g^4 * (3 * (|x-y| / (3*g))) = g^3 * |x-y| := by field_simp;ring
  rw [he]
  linarith only [sq_nonneg (|x-y| - g^3/2),sq_abs (x-y),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ g^6)]

variable {n : Type} [Fintype n] [DecidableEq n]

def supp (t : n → ℝ) := univ.filter (fun i => t i ≠ 0)

theorem support_bound {M : n → n → ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) (hr : ∀ i, ∑ j, M i j = 1)
    (t : n → ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ S : Finset n, (∀ i ∈ S, g ≤ t i) ∧ (∀ i ∉ S, t i ≤ 2*g) ∧
      g^4 * form M (ind S) ≤ form M t + g^6/4 * (supp t).card := by
  let T := fun i => t i / (3*g)
  obtain ⟨s,h1,h2,h⟩ := layer M T
  refine ⟨roundSet T s,?_,?_,?_⟩
  · intro i hi
    have h' := clip_left (h1.trans_le (mem_filter.mp hi).2)
    change 1/3 ≤ t i/(3*g) at h'
    linarith only [(le_div_iff₀ (by positivity : 0 < 3*g)).mp h']
  · intro i hi
    have h' : clip (T i) < s := lt_of_not_ge
      (fun h' => hi (mem_filter.mpr ⟨mem_univ _,h'⟩))
    have hc : t i/(3*g) ≤ 2/3 := clip_right (h'.trans_le h2)
    linarith only [(div_le_iff₀ (by positivity : 0 < 3*g)).mp hc]
  have hw : g^4 * (2 * form M (ind (roundSet T s))) ≤
      (∑ i, ∑ j, M i j * (t i - t j)^2) +
      g^6/4 * (∑ i, ∑ j, M i j * (lit (t i) + lit (t j))) := by
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_left_comm (g^4),mul_left_comm (g^6/4),← mul_add]
    exact mul_le_mul_of_nonneg_left (support_young (t i) (t j) hg) (hm i j)
  have ht : ∑ i, lit (t i) = ((supp t).card : ℝ) := by
    simp only [lit,supp,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [Cheeger.marginals hs hr (fun i => lit (t i)),ht] at hw
  unfold form at *
  linarith only [hw]

end LinearTest.Internal.Improvement
