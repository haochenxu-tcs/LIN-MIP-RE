import LinearTest.Fourier
import LinearTest.HonestCoefficient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# From rounded phases to fitted characters

First part of H.2(i) and the frequency-agreement estimate used in H.2(ii)
and F.1(ii). All inequalities use squared normalized L² errors.
-/

noncomputable section
namespace LinearTest.Probe

open Finset Fourier
open Coefficient (Near delta)
open scoped BigOperators ComplexConjugate Classical

/-- A phase in turns. -/
def phase (x : ℝ) : ℂ := (Circle.exp (2 * Real.pi * x) : ℂ)

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Circle.norm_coe _

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [mul_add, Circle.exp_add, Circle.coe_mul]

theorem phase_int (k : ℤ) : phase k = 1 := by
  unfold phase
  rw [Circle.exp_two_pi_mul_int, Circle.coe_one]

theorem phase_dist (x y : ℝ) : ‖phase x - phase y‖ = ‖phase (x - y) - 1‖ := by
  rw [← mul_one ‖phase (x - y) - 1‖, ← phase_norm y, ← norm_mul,
    sub_mul, ← phase_add, sub_add_cancel, one_mul]

/-- On a scale at most 1/32, the linear and quadratic terms give a
chordal distance bound sufficient for the manuscript's constants. -/
theorem chord {ε x : ℝ} (h : Near ε x) (hs : ε ≤ 1 / 32) :
    ‖phase x - 1‖ ≤ 10 * ε := by
  obtain ⟨k, hk⟩ := h
  let z : ℂ := ((2 * Real.pi * (x - k) : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 8 * ε := by
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact mul_le_mul (by linarith [Real.pi_le_four]) hk (abs_nonneg _) (by norm_num)
  have ht : ‖z‖ ≤ 1 / 4 := by linarith only [hz, hs]
  have hl := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith only [ht])
  have he : ‖phase x - 1‖ = ‖Complex.exp z - 1‖ := by
    conv_lhs => rw [← phase_int k, phase_dist, phase, Circle.coe_exp]
  rw [he]
  have hb := norm_sub_le_norm_sub_add_norm_sub (Complex.exp z - 1) z 0
  rw [sub_zero, sub_zero] at hb
  linarith only [hb, hl, hz, mul_le_mul_of_nonneg_left ht (norm_nonneg z)]

/-- Indicator of a failed comparison. -/
def bad (P : Prop) : ℝ := if P then 0 else 1

theorem comparison {ε : ℝ} (hε : ε ≤ 1 / 32) (x y : ℝ) :
    ‖phase x - phase y‖ ^ 2 ≤
      (10 * ε)^2 + 4 * bad (Near ε (x - y)) := by
  by_cases h : Near ε (x - y)
  · rw [bad, if_pos h, mul_zero, add_zero, phase_dist]
    exact pow_le_pow_left₀ (norm_nonneg _) (chord h hε) _
  · rw [bad, if_neg h, mul_one]
    have hb := norm_sub_le (phase x) (phase y)
    rw [phase_norm, phase_norm] at hb
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2, sq_nonneg (10 * ε)]

variable {X I G : Type*} [Fintype X] [Nonempty X] [AddCommGroup G] [Fintype G]

def tripleFailure (a b c : X → G → ℝ) : ℝ :=
  𝔼 x, 𝔼 t, 𝔼 u, bad (Near (10 * delta) (c x (t + u) - a x t - b x u))

/-- The manuscript's q. -/
def q (ξ : ℝ) := 100 * delta + 10 * Real.sqrt ξ

theorem mean_loss (a b c : X → G → ℝ) {ξ : ℝ} (h : tripleFailure a b c ≤ ξ) :
    (𝔼 x, loss (phase ∘ a x) (phase ∘ b x) (phase ∘ c x)) ≤ (q ξ)^2 := by
  have hd : 0 < delta := by norm_num [delta, Coefficient.mesh]
  have he : 10 * delta ≤ 1 / 32 := by norm_num [delta, Coefficient.mesh]
  have hξ : 0 ≤ ξ := by
    refine le_trans ?_ h
    unfold tripleFailure
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => by
      unfold bad
      split <;> norm_num
  have h₀ (x : X) (t u : G) := comparison he (c x (t + u)) (a x t + b x u)
  calc
    _ ≤ 𝔼 x, 𝔼 t, 𝔼 u, ((10 * (10 * delta))^2 +
        4 * bad (Near (10 * delta) (c x (t + u) - a x t - b x u))) := by
      refine expect_le_expect fun x _ => expect_le_expect fun t _ => expect_le_expect fun u _ => ?_
      simpa only [Function.comp_apply, phase_add, sub_add_eq_sub_sub] using h₀ x t u
    _ = (10 * (10 * delta))^2 + 4 * tripleFailure a b c := by
      simp only [tripleFailure, expect_add_distrib, Fintype.expect_const, ← mul_expect]
    _ ≤ (q ξ)^2 := by
      unfold q
      linarith only [h, hξ, Real.sq_sqrt hξ, mul_nonneg hd.le (Real.sqrt_nonneg ξ)]

/-- H.2(i), first-probe fitting at all base points, with the squared error
averaged over the base and probe coordinates. The character at each base
point may be any maximizer, including the least-frequency tie-break. -/
theorem fit_rounded (a b c : X → G → ℝ) {ξ : ℝ} (h : tripleFailure a b c ≤ ξ)
    (χ : X → AddChar G ℂ)
    (hm : ∀ x ψ, ‖coeff (phase ∘ c x) ψ‖ ≤ ‖coeff (phase ∘ c x) (χ x)‖) :
    ∃ γ : X → ℂ, (∀ x, ‖γ x‖ = 1) ∧
      (𝔼 x, err (phase ∘ a x) (γ x) (χ x)) ≤ (2 * q ξ)^2 := by
  have hp (d : G → ℝ) : IsPhase (phase ∘ d) := fun t => phase_norm _
  have hf (x : X) : ∃ γ, ‖γ‖ = 1 ∧ err (phase ∘ a x) γ (χ x) ≤
      4 * loss (phase ∘ a x) (phase ∘ b x) (phase ∘ c x) := by
    obtain ⟨γ, _, _, hγ, _, _, _, he, _⟩ :=
      fit_three _ _ _ (hp (a x)) (hp (b x)) (hp (c x)) (χ x) (hm x)
    exact ⟨γ, hγ, he⟩
  choose γ hγ he using hf
  refine ⟨γ, hγ, ?_⟩
  have h₁ := expect_le_expect (s := univ) fun x _ => he x
  rw [← mul_expect] at h₁
  linarith only [h₁, mean_loss a b c h]

section Products

variable [Fintype I]

omit [Fintype I] in
/-- Telescoping along an arbitrary finite family of phases. -/
theorem prod_dist (f g : I → ℂ) (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1)
    (s : Finset I) : ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (g i * ∏ j ∈ s, f j) _) ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_prod, hg i, prod_eq_one (fun j _ => hf j),
      one_mul, mul_one]
    exact add_le_add le_rfl ih

/-- Weighted Cauchy bound. The factor two accounts for a fitted probe's
L² cost of 2q, compared with q for the comparison itself. -/
private theorem weighted (r : ℝ) (d : I → ℝ) :
    (r + ∑ i, d i)^2 ≤ (2 * (Fintype.card I : ℝ) + 1) * (r^2 + (∑ i, d i ^ 2) / 2) := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
  have hd : ∑ i, 2 * r * d i ≤ ∑ i : I, (2 * r^2 + d i ^ 2 / 2) := by
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (d i - 2 * r)]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div] at hd
  linarith only [hc, hd]

/-- Exact cost of a wrong frequency, even with an arbitrary global unit phase. -/
theorem wrong_character (χ : AddChar G ℂ) (hχ : χ ≠ 0) (z : ℂ) (hz : ‖z‖ = 1) :
    (𝔼 t, ‖z * χ t - 1‖^2) = 2 := by
  have he : coeff (fun _ : G => 1) χ = 0 := by
    have hneg : -χ ≠ 0 := neg_ne_zero.mpr hχ
    have he' : (𝔼 t, (-χ) t) = 0 := AddChar.expect_eq_zero_iff_ne_zero.mpr hneg
    simpa only [coeff, one_mul, AddChar.neg_apply, AddChar.map_neg_eq_conj] using he'
  have hf := err_eq (fun _ : G => 1) (fun _ => norm_one) χ z hz
  rw [he, zero_mul, Complex.zero_re, mul_zero, sub_zero] at hf
  exact Eq.trans (expect_congr rfl (fun t _ => by rw [norm_sub_rev])) hf

private theorem point_estimate (f g : I → ℂ) (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    ‖(∏ i, g i) - 1‖^2 ≤ (2 * (Fintype.card I : ℝ) + 1) *
      (‖(∏ i, f i) - 1‖^2 + (∑ i, ‖f i - g i‖^2) / 2) := by
  refine le_trans ?_ (weighted ‖(∏ i, f i) - 1‖ (fun i => ‖f i - g i‖))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have ht := norm_sub_le_norm_sub_add_norm_sub (∏ i, g i) (∏ i, f i) 1
  rw [norm_sub_rev (∏ i, g i) (∏ i, f i), add_comm] at ht
  exact ht.trans (add_le_add le_rfl (prod_dist f g hf hg univ))

private theorem slice_estimate (f : I → G → ℂ) (γ : I → ℂ) (χ : I → AddChar G ℂ)
    (hf : ∀ i, IsPhase (f i)) (hγ : ∀ i, ‖γ i‖ = 1) :
    2 * bad ((∑ i, χ i) = 0) ≤ (2 * (Fintype.card I : ℝ) + 1) *
      ((𝔼 t, ‖(∏ i, f i t) - 1‖^2) + (∑ i, err (f i) (γ i) (χ i)) / 2) := by
  have hg (i : I) (t : G) : ‖γ i * χ i t‖ = 1 := by
    rw [norm_mul, hγ i, AddChar.norm_apply, mul_one]
  have hp := expect_le_expect (s := univ) fun (t : G) _ =>
    point_estimate (fun i => f i t) (fun i => γ i * χ i t) (fun i => hf i t) (fun i => hg i t)
  simp only [← mul_expect, expect_add_distrib, div_eq_mul_inv, ← expect_mul, expect_sum_comm,
    prod_mul_distrib, ← AddChar.sum_apply] at hp
  simp only [err, div_eq_mul_inv]
  refine le_trans ?_ hp
  by_cases hχ : (∑ i, χ i) = 0
  · rw [bad, if_pos hχ, mul_zero]
    exact expect_nonneg fun _ _ => sq_nonneg _
  · have hz : ‖∏ i, γ i‖ = 1 := by rw [norm_prod]; exact prod_eq_one (fun i _ => hγ i)
    rw [bad, if_neg hχ, mul_one, wrong_character _ hχ _ hz]

omit [Nonempty X] in
/-- The fitted comparison estimate in H.2 and F.1. The index I counts
factors *with multiplicity*. It may include conjugate factors. X is the
base-point space. The conclusion counts the base slices with a nontrivial
product character, irrespective of the fitted phase offsets. -/
theorem product_agreement (f : X → I → G → ℂ) (γ : X → I → ℂ)
    (χ : X → I → AddChar G ℂ) (r : ℝ)
    (hf : ∀ x i, IsPhase (f x i)) (hγ : ∀ x i, ‖γ x i‖ = 1)
    (hfit : ∀ i, (𝔼 x, err (f x i) (γ x i) (χ x i)) ≤ (2 * r)^2)
    (hcheck : (𝔼 x, 𝔼 t, ‖(∏ i, f x i t) - 1‖^2) ≤ r^2) :
    2 * (𝔼 x, bad ((∑ i, χ x i) = 0)) ≤ ((2 * (Fintype.card I : ℝ) + 1) * r)^2 := by
  have hp := expect_le_expect (s := univ) fun x _ =>
    slice_estimate (f x) (γ x) (χ x) (hf x) (hγ x)
  simp only [← mul_expect, expect_add_distrib, div_eq_mul_inv, ← expect_mul, expect_sum_comm] at hp
  have hs : ∑ i, (𝔼 x, err (f x i) (γ x i) (χ x i)) ≤ ∑ _ : I, (2 * r)^2 :=
    sum_le_sum fun i _ => hfit i
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  refine hp.trans ?_
  calc
    _ ≤ (2 * (Fintype.card I : ℝ) + 1) * (r^2 + (Fintype.card I : ℝ) * (2 * r)^2 / 2) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hcheck (by linarith only [hs])) (by positivity)
    _ = _ := by ring


omit [Fintype I] in
theorem phase_sum (f : I → ℝ) (s : Finset I) : phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]

/-- For a circular comparison of at most seven factors, H.2 bounds the
fraction of base points failing the fitted character equation by 200q².
Here f contains signed phase values, with repetitions for integer powers. -/
theorem seven_factor (f : X → I → G → ℝ) (γ : X → I → ℂ)
    (χ : X → I → AddChar G ℂ) {ξ : ℝ} (hn : Fintype.card I ≤ 7)
    (hγ : ∀ x i, ‖γ x i‖ = 1)
    (hfit : ∀ i, (𝔼 x, err (phase ∘ f x i) (γ x i) (χ x i)) ≤ (2 * q ξ)^2)
    (hcheck : (𝔼 x, 𝔼 t, bad (Near (10 * delta) (∑ i, f x i t))) ≤ ξ) :
    (𝔼 x, bad ((∑ i, χ x i) = 0)) ≤ 200 * (q ξ)^2 := by
  have hd : 0 < delta := by norm_num [delta, Coefficient.mesh]
  have he : 10 * delta ≤ 1 / 32 := by norm_num [delta, Coefficient.mesh]
  have hξ : 0 ≤ ξ := by
    refine le_trans ?_ hcheck
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by unfold bad; split <;> norm_num
  have h₀ (x : X) (t : G) :
      ‖(∏ i, phase (f x i t)) - 1‖ ^ 2 ≤
        (10 * (10 * delta))^2 + 4 * bad (Near (10 * delta) (∑ i, f x i t)) := by
    have hh := comparison he (∑ i, f x i t) 0
    rw [phase_sum, sub_zero, show phase 0 = 1 by simp [phase]] at hh
    exact hh
  have h₁ := expect_le_expect (s := univ) fun x _ =>
    expect_le_expect (s := univ) fun t _ => h₀ x t
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h₁
  have h₂ : (𝔼 x, 𝔼 t, ‖(∏ i, phase (f x i t)) - 1‖ ^ 2) ≤ (q ξ)^2 := by
    unfold q
    linarith only [h₁, hcheck, hξ, Real.sq_sqrt hξ, mul_nonneg hd.le (Real.sqrt_nonneg ξ)]
  have hp := product_agreement (fun x i => phase ∘ f x i) γ χ (q ξ)
    (fun _ _ _ => phase_norm _) hγ hfit h₂
  have hn' : (Fintype.card I : ℝ) ≤ 7 := by exact_mod_cast hn
  have hc : (2 * (Fintype.card I : ℝ) + 1)^2 ≤ (15 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hn']) 2
  rw [mul_pow] at hp
  linarith only [hp, mul_le_mul_of_nonneg_right hc (sq_nonneg (q ξ)), sq_nonneg (q ξ)]

end Products

/-- The one-step quotient cancels the fitted global phase. The proof
also works at any other fixed shift. -/
theorem derivative_bound (f : G → ℂ) (γ : ℂ) (χ : AddChar G ℂ) (s : G)
    (hf : IsPhase f) :
    (𝔼 t, ‖f (t + s) / f t - χ s‖^2) ≤ 4 * err f γ χ := by
  let d := fun t => ‖f t - γ * χ t‖^2
  have h (t : G) : ‖f (t + s) / f t - χ s‖^2 ≤ 2 * d (t + s) + 2 * d t := by
    have ht : f t ≠ 0 := norm_ne_zero_iff.mp (by rw [hf]; exact one_ne_zero)
    have h₁ : ‖f (t + s) / f t - χ s‖ = ‖f (t + s) - f t * χ s‖ := by
      rw [← mul_one ‖_ / _ - _‖, ← hf t, ← norm_mul, sub_mul, div_mul_cancel₀ _ ht,
        mul_comm (χ s)]
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (f (t+s)) (γ * χ (t+s)) (f t * χ s)
    have h₃ : ‖γ * χ (t + s) - f t * χ s‖ = ‖f t - γ * χ t‖ := by
      rw [χ.map_add_eq_mul, ← mul_assoc, ← sub_mul, norm_mul, χ.norm_apply, mul_one,
        norm_sub_rev]
    rw [h₃] at h₂
    rw [h₁]
    unfold d
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₂ 2,
      sq_nonneg (‖f (t+s) - γ * χ (t+s)‖ - ‖f t - γ * χ t‖)]
  have he := expect_le_expect (s := univ) fun t _ => h t
  have hs : (𝔼 t, d (t + s)) = 𝔼 t, d t :=
    Fintype.expect_equiv (Equiv.addRight s) _ d (fun _ => rfl)
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, hs] at he
  change _ ≤ 4 * (𝔼 t, d t)
  linarith only [he]

omit [Nonempty X] in
/-- H.2(i), 4q derivative error in L², averaged over the base. -/
theorem derivative_mean (f : X → G → ℂ) (γ : X → ℂ) (χ : X → AddChar G ℂ)
    (s : G) (r : ℝ) (hf : ∀ x, IsPhase (f x))
    (h : (𝔼 x, err (f x) (γ x) (χ x)) ≤ (2 * r)^2) :
    (𝔼 x, 𝔼 t, ‖f x (t + s) / f x t - χ x s‖^2) ≤ (4 * r)^2 := by
  have he := expect_le_expect (s := univ) fun x _ =>
    derivative_bound (f x) (γ x) (χ x) s (hf x)
  rw [← mul_expect] at he
  linarith only [he, h]

theorem phase_sub (x y : ℝ) : phase (x - y) = phase x / phase y := by
  have hy : phase y ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
  exact (eq_div_iff hy).mpr (by rw [← phase_add, sub_add_cancel])

/-- The comparison of a derivative against a real bin yields the 5q
fitted-frequency bound used for both scalar probes and chart lifts. -/
theorem lift_mean (f : X → G → ℝ) (γ : X → ℂ) (χ : X → AddChar G ℂ)
    (s : G) (b : X → ℝ) {ξ : ℝ}
    (hfit : (𝔼 x, err (phase ∘ f x) (γ x) (χ x)) ≤ (2 * q ξ)^2)
    (hcheck : (𝔼 x, 𝔼 t, bad (Near (10 * delta) (f x (t + s) - f x t - b x))) ≤ ξ) :
    (𝔼 x, ‖phase (b x) - χ x s‖^2) ≤ (5 * q ξ)^2 := by
  have hd : 0 < delta := by norm_num [delta, Coefficient.mesh]
  have he : 10 * delta ≤ 1 / 32 := by norm_num [delta, Coefficient.mesh]
  have hξ : 0 ≤ ξ := by
    refine le_trans ?_ hcheck
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by unfold bad; split <;> norm_num
  let d := fun x t => phase (f x (t + s)) / phase (f x t)
  have h₀ (x : X) (t : G) : ‖d x t - phase (b x)‖ ^ 2 ≤
      (10 * (10 * delta))^2 + 4 * bad (Near (10 * delta) (f x (t + s) - f x t - b x)) := by
    unfold d
    rw [← phase_sub]
    exact comparison he _ _
  have h₁ := expect_le_expect (s := univ) fun x _ =>
    expect_le_expect (s := univ) fun t _ => h₀ x t
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h₁
  have h₂ : (𝔼 x, 𝔼 t, ‖d x t - phase (b x)‖ ^ 2) ≤ (q ξ)^2 := by
    unfold q
    linarith only [h₁, hcheck, hξ, Real.sq_sqrt hξ, mul_nonneg hd.le (Real.sqrt_nonneg ξ)]
  have h₃ : (𝔼 x, 𝔼 t, ‖d x t - χ x s‖^2) ≤ (4 * q ξ)^2 :=
    derivative_mean (fun x => phase ∘ f x) γ χ s (q ξ) (fun _ _ => phase_norm _) hfit
  have h₄ (x : X) (t : G) : ‖phase (b x) - χ x s‖^2 ≤
      5 * ‖d x t - phase (b x)‖^2 + 5 / 4 * ‖d x t - χ x s‖^2 := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (phase (b x)) (d x t) (χ x s)
    rw [norm_sub_rev (phase (b x)) (d x t)] at ht
    linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
      sq_nonneg (4 * ‖d x t - phase (b x)‖ - ‖d x t - χ x s‖)]
  have h₅ := expect_le_expect (s := univ) fun x _ =>
    expect_le_expect (s := univ) fun t _ => h₄ x t
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h₅
  linarith only [h₂, h₃, h₅]

end LinearTest.Probe
