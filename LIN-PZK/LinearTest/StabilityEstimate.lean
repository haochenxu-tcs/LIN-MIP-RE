import LinearTest.StabilityCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Error accounting for flexible permutation stability (P (A1))

The extension and action are fixed before choosing the distribution
of h. Its only contribution is the average multiplication error in the
corresponding columns. Bijectivity of V h controls the second bad event.
-/
noncomputable section
namespace LinearTest.Stability
open Finset
open scoped Classical BigOperators

variable {F X : Type} [Group F] [Fintype F] [Fintype X]
  (V : F → Equiv.Perm X) (t : ℝ)

private def bad (x : X) : ℝ := if ¬ Good V t x then 1 else 0

theorem mean_err (h : F) : (𝔼 x, err V x h) = defect V h := by
  unfold err d
  rw [expect_comm]
  rfl

theorem eps_nonnegative : 0 ≤ eps V := by
  unfold eps
  exact expect_nonneg fun h _ => (mean_err V h).symm ▸
    (show 0 ≤ 𝔼 x, err V x h from expect_nonneg fun _ _ => err_nonneg ..)

omit [Fintype X] in
private theorem bad_nonneg (x : X) : 0 ≤ bad V t x := by unfold bad; split <;> norm_num

private theorem mean_bad (ht : 0 < t) : (𝔼 x, bad V t x) ≤ eps V / t^2 := by
  have he : (𝔼 x, 𝔼 h, err V x h) = eps V := by
    rw [expect_comm]
    simp only [mean_err,eps]
  rw [← he,expect_div]
  refine expect_le_expect fun x _ => ?_
  rw [le_div_iff₀ (by positivity : 0 < t^2)]
  unfold bad
  split
  next h =>
    rw [one_mul]
    exact (lt_of_not_ge (show ¬(𝔼 h, err V x h) ≤ t^2 from h)).le
  · rw [zero_mul]
    exact expect_nonneg fun _ _ => err_nonneg ..

theorem bad_count (ht : 0 < t) :
    (Fintype.card {x // ¬ Good V t x} : ℝ) ≤ eps V / t^2 * Fintype.card X := by
  have h := mul_le_mul_of_nonneg_left (mean_bad V t ht) (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
  rw [Fintype.card_mul_expect,mul_comm] at h
  rw [Fintype.card_subtype]
  simpa only [bad,sum_boole] using h

variable {Y : Type} (e : X ↪ Y) (W : F →* Equiv.Perm Y)
    (he : ∀ h x, Good V t x → Good V t (V h x) → err V x h ≤ t → W h (e x) = e (V h x))

include he

omit [Fintype X] in
private theorem pointwise (ht : 0 < t) (h : F) (x : X) :
    fail (W h (e x)) (e (V h x)) ≤ bad V t x + bad V t (V h x) + err V x h / t := by
  have ha := bad_nonneg V t x
  have hb := bad_nonneg V t (V h x)
  have hc : 0 ≤ err V x h / t := div_nonneg (err_nonneg ..) ht.le
  unfold fail
  split
  · exact add_nonneg (add_nonneg ha hb) hc
  next hne =>
    by_cases hx : Good V t x
    · by_cases hy : Good V t (V h x)
      · have hlt : t < err V x h := lt_of_not_ge fun hs => hne (he h x hx hy hs)
        exact le_add_of_nonneg_of_le (add_nonneg ha hb) ((one_le_div ht).mpr hlt.le)
      · have h1 : bad V t (V h x) = 1 := if_pos hy
        rw [h1]
        exact (le_add_of_nonneg_left ha).trans (le_add_of_nonneg_right hc)
    · have h1 : bad V t x = 1 := if_pos hx
      rw [h1]
      exact (le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right hc)

theorem column_error (ht : 0 < t) (h : F) :
    (𝔼 x, fail (W h (e x)) (e (V h x))) ≤ 2 * eps V / t^2 + defect V h / t := by
  have hb : (𝔼 x, bad V t (V h x)) = 𝔼 x, bad V t x :=
    Fintype.expect_equiv (V h) _ _ (fun _ => rfl)
  have hh := expect_le_expect (s := univ) (fun x _ => pointwise V t e W he ht h x)
  rw [expect_add_distrib,expect_add_distrib,hb,← expect_div,mean_err] at hh
  rw [mul_div_assoc,two_mul]
  exact hh.trans (add_le_add_right (add_le_add (mean_bad V t ht) (mean_bad V t ht)) _)

omit he in
theorem law_error (ht : 0 < t) {Y : Type} (e : X ↪ Y) (W : F →* Equiv.Perm Y)
    (he : ∀ h x, Good V t x → Good V t (V h x) → err V x h ≤ t → W h (e x) = e (V h x))
    (ν : F → ℝ) (hn : ∀ h, 0 ≤ ν h) (hs : ∑ h, ν h = 1) :
    (∑ h, ν h * (𝔼 x, fail (W h (e x)) (e (V h x)))) ≤
      2 * eps V / t^2 + (∑ h, ν h * defect V h) / t := by
  have hh := sum_le_sum (s := univ) (fun h _ =>
    mul_le_mul_of_nonneg_left (column_error V t e W he ht h) (hn h))
  simpa only [mul_add,div_eq_mul_inv,← mul_assoc,sum_add_distrib,← sum_mul,hs,one_mul] using hh

end LinearTest.Stability
