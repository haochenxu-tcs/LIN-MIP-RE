import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-!
# Fitting the three probes (primary H.1, accompanying A.1)
Uniform averages, with the Fourier coefficient normalized by the group size.
We square the L² bounds. Our estimates hold for every maximizing character.
-/
noncomputable section
namespace LinearTest.Fourier
open Finset
open scoped BigOperators ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

def coeff (f : G → ℂ) (χ : AddChar G ℂ) : ℂ := 𝔼 t, f t * conj (χ t)

def loss (a b c : G → ℂ) : ℝ := 𝔼 t, 𝔼 u, ‖c (t + u) - a t * b u‖ ^ 2

def err (f : G → ℂ) (γ : ℂ) (χ : AddChar G ℂ) : ℝ := 𝔼 t, ‖f t - γ * χ t‖ ^ 2

def IsPhase (f : G → ℂ) : Prop := ∀ t, ‖f t‖ = 1

theorem inversion (f : G → ℂ) (t : G) :
    (∑ χ : AddChar G ℂ, coeff f χ * χ t) = f t := by
  classical
  simp only [coeff, expect_mul, ← expect_sum_comm]
  have h (x : G) (χ : AddChar G ℂ) :
      f x * conj (χ x) * χ t = f x * χ (t - x) := by
    rw [sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_conj]
    ring
  simp only [h, ← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero,
    Fintype.expect_eq_sum_div_card, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast (Fintype.card_ne_zero (α := G)))

private theorem re_avg {α : Type*} [Fintype α] (f : α → ℂ) :
    (𝔼 i, f i).re = 𝔼 i, (f i).re := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum]

private theorem conj_avg {α : Type*} [Fintype α] (f : α → ℂ) :
    conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

private theorem conj_coeff (f : G → ℂ) (χ : AddChar G ℂ) :
    conj (coeff f χ) = 𝔼 x, conj (f x) * χ x := by
  simp only [coeff, conj_avg, map_mul, starRingEnd_self_apply]

theorem parseval (f : G → ℂ) (hf : IsPhase f) :
    ∑ χ : AddChar G ℂ, ‖coeff f χ‖ ^ 2 = 1 := by
  have h : ∑ χ : AddChar G ℂ, coeff f χ * conj (coeff f χ) = 1 := by
    calc
      _ = 𝔼 x, ∑ χ : AddChar G ℂ, coeff f χ * χ x * conj (f x) := by
        rw [expect_sum_comm]
        refine sum_congr rfl fun χ _ => ?_
        rw [conj_coeff, mul_expect]
        apply expect_congr rfl
        intro x _
        ring
      _ = 𝔼 x, f x * conj (f x) := by simp only [← sum_mul, inversion]
      _ = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf _, Fintype.expect_const]
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re,
    Complex.one_re] using congrArg Complex.re h

def corr (a b c : G → ℂ) : ℂ := 𝔼 t, 𝔼 u, c (t + u) * conj (a t * b u)

theorem corr_eq (a b c : G → ℂ) :
    corr a b c = ∑ χ : AddChar G ℂ, coeff c χ * conj (coeff a χ) * conj (coeff b χ) := by
  calc
    _ = 𝔼 t, 𝔼 u, ∑ χ : AddChar G ℂ, coeff c χ * χ (t + u) * conj (a t * b u) := by
      simp only [← sum_mul, inversion, corr]
    _ = _ := by
      simp only [expect_sum_comm]
      apply sum_congr rfl
      intro χ _
      simp only [conj_coeff, mul_expect, expect_mul, map_mul, AddChar.map_add_eq_mul]
      rw [expect_comm]
      refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
      ring

theorem corr_le (a b c : G → ℂ) (ha : IsPhase a) (hb : IsPhase b)
    (χ : AddChar G ℂ) (hm : ∀ ψ, ‖coeff c ψ‖ ≤ ‖coeff c χ‖) :
    (corr a b c).re ≤ ‖coeff c χ‖ := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (AddChar G ℂ))
    (fun ψ => ‖coeff a ψ‖) (fun ψ => ‖coeff b ψ‖)
  rw [parseval a ha, parseval b hb] at h
  have h' : ∑ ψ : AddChar G ℂ, ‖coeff a ψ‖ * ‖coeff b ψ‖ ≤ 1 := by nlinarith
  refine (Complex.re_le_norm _).trans ?_
  rw [corr_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ ψ : AddChar G ℂ, ‖coeff c χ‖ * (‖coeff a ψ‖ * ‖coeff b ψ‖) := by
      apply sum_le_sum
      intro ψ _
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm ψ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖coeff c χ‖ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (norm_nonneg _) h'

private theorem phase_dist {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ^ 2 = 2 - 2 * (z * conj w).re := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hz, hw]
  ring

theorem loss_eq (a b c : G → ℂ) (ha : IsPhase a) (hb : IsPhase b) (hc : IsPhase c) :
    loss a b c = 2 - 2 * (corr a b c).re := by
  have h (t u : G) := phase_dist (hc (t + u))
    (show ‖a t * b u‖ = 1 by rw [norm_mul, ha, hb, one_mul])
  simp only [loss, h, corr, re_avg, expect_sub_distrib, Fintype.expect_const, ← mul_expect]

theorem err_eq (f : G → ℂ) (hf : IsPhase f) (χ : AddChar G ℂ) (γ : ℂ) (hγ : ‖γ‖ = 1) :
    err f γ χ = 2 - 2 * (coeff f χ * conj γ).re := by
  have h (t : G) := phase_dist (hf t)
    (show ‖γ * χ t‖ = 1 by rw [norm_mul, hγ, χ.norm_apply, one_mul])
  have he (t : G) : f t * conj (γ * χ t) = f t * conj (χ t) * conj γ := by
    rw [map_mul]; ring
  simp only [err, h, he, coeff, expect_mul, re_avg, expect_sub_distrib, Fintype.expect_const,
    ← mul_expect]

theorem align (z : ℂ) : ∃ γ : ℂ, ‖γ‖ = 1 ∧ (z * conj γ).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hn]
  · rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
      Complex.div_ofReal_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq,
      mul_div_cancel_right₀ _ hn]

/-- The best fit of the third probe. -/
theorem third_fit (a b c : G → ℂ) (ha : IsPhase a) (hb : IsPhase b) (hc : IsPhase c)
    (χ : AddChar G ℂ) (hm : ∀ ψ, ‖coeff c ψ‖ ≤ ‖coeff c χ‖) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ err c γ χ ≤ loss a b c := by
  obtain ⟨γ, hγ, hg⟩ := align (coeff c χ)
  refine ⟨γ, hγ, ?_⟩
  rw [err_eq c hc χ γ hγ, hg, loss_eq a b c ha hb hc]
  linarith only [corr_le a b c ha hb χ hm]

private theorem avg_shift (f : G → ℝ) (t : G) : (𝔼 u, f (t + u)) = 𝔼 u, f u :=
  Fintype.expect_equiv (Equiv.addLeft t) _ f (fun _ => rfl)

private theorem triangle_sq (x y z : ℂ) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖y - z‖ ^ 2 + 2 * ‖y - x‖ ^ 2 := by
  have h : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  rw [norm_sub_rev x y] at h
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [h', sq_nonneg (‖y - x‖ - ‖y - z‖)]

/-- Average out one coordinate and use its best slice. This avoids a
separate phase choice from the product of the two Fourier coefficients. -/
theorem first_fit (a b c : G → ℂ) (hb : IsPhase b) (χ : AddChar G ℂ)
    (γ : ℂ) (hγ : ‖γ‖ = 1) (hc : err c γ χ ≤ loss a b c) :
    ∃ γa : ℂ, ‖γa‖ = 1 ∧ err a γa χ ≤ 4 * loss a b c := by
  let E := fun t u => ‖a t * b u - γ * χ (t + u)‖ ^ 2
  have h : (𝔼 t, 𝔼 u, E t u) ≤ 2 * err c γ χ + 2 * loss a b c := by
    have he : (𝔼 t, 𝔼 u, ‖c (t + u) - γ * χ (t + u)‖ ^ 2) = err c γ χ := by
      have he' (t : G) := avg_shift (fun v => ‖c v - γ * χ v‖ ^ 2) t
      simp only [he', Fintype.expect_const, err]
    rw [← he, loss, mul_expect, mul_expect, ← expect_add_distrib]
    apply expect_le_expect
    intro t _
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact expect_le_expect (fun u _ => triangle_sq (a t * b u) (c (t + u)) (γ * χ (t + u)))
  rw [expect_comm] at h
  obtain ⟨u, _, hu⟩ := exists_min_image univ (fun u => 𝔼 t, E t u) univ_nonempty
  have hh : (𝔼 t, E t u) ≤ 4 * loss a b c := by
    have hm : (𝔼 t, E t u) ≤ 𝔼 v, 𝔼 t, E t v := le_expect univ_nonempty hu
    linarith only [h, hm, hc]
  have hb' : b u ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  refine ⟨γ * χ u / b u, by rw [norm_div, norm_mul, hγ, χ.norm_apply, hb, one_mul, div_one], ?_⟩
  refine le_trans (le_of_eq ?_) hh
  unfold err
  apply expect_congr rfl
  intro t _
  have he : (a t - γ * χ u / b u * χ t) * b u = a t * b u - γ * χ (t + u) := by
    rw [sub_mul, χ.map_add_eq_mul, mul_right_comm (_ / _), div_mul_cancel₀ _ hb']
    ring
  unfold E
  rw [← he, norm_mul, hb, mul_one]

theorem swap_loss (a b c : G → ℂ) : loss b a c = loss a b c := by
  unfold loss
  rw [expect_comm]
  exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by
    rw [add_comm y x, mul_comm (b y)]

/-- H.1, with mean squares instead of their square roots. -/
theorem fit_three (a b c : G → ℂ) (ha : IsPhase a) (hb : IsPhase b) (hc : IsPhase c)
    (χ : AddChar G ℂ) (hm : ∀ ψ, ‖coeff c ψ‖ ≤ ‖coeff c χ‖) :
    ∃ γa γb γc : ℂ, ‖γa‖ = 1 ∧ ‖γb‖ = 1 ∧ ‖γc‖ = 1 ∧
      err c γc χ ≤ loss a b c ∧ err a γa χ ≤ 4 * loss a b c ∧
      err b γb χ ≤ 4 * loss a b c := by
  obtain ⟨γc, hγc, h⟩ := third_fit a b c ha hb hc χ hm
  obtain ⟨γa, hγa, ea⟩ := first_fit a b c hb χ γc hγc h
  have hs := first_fit b a c ha χ γc hγc
  rw [swap_loss a b c] at hs
  obtain ⟨γb, hγb, eb⟩ := hs h
  exact ⟨γa, γb, γc, hγa, hγb, hγc, h, ea, eb⟩

theorem maximizing (c : G → ℂ) : ∃ χ : AddChar G ℂ, ∀ ψ, ‖coeff c ψ‖ ≤ ‖coeff c χ‖ := by
  obtain ⟨χ, _, h⟩ := exists_max_image univ (fun ψ => ‖coeff c ψ‖) univ_nonempty
  exact ⟨χ, fun ψ => h ψ (mem_univ _)⟩

end LinearTest.Fourier
