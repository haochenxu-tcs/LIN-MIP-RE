import LinearTest.Lift

/-!
# From the small-angle test to the corrected mean

H.2(iii). The proof works with squared distances throughout. Its input is
the measured derivative test and the fitted probe error. It supplies the
complex mean needed by B.2 without any restriction on the period.
-/
noncomputable section
namespace LinearTest.CorrectedMean

open Finset
open scoped BigOperators
open LinearTest.Product (Phase e corrected)
open LinearTest.Probe (phase bad)
open LinearTest.Coefficient (Near)
variable {M : ℕ} [NeZero M]

/-- Compare a fitted frequency with a small measured phase. -/
theorem pointwise (x : ℝ) (p : Phase) :
    2 - 2 * (e p).re ≤
      2 * ‖phase x - e p‖^2 + (1 / 8 + 8 * bad (Near (1 / 40) x)) := by
  have hc := Probe.comparison (by norm_num : (1 : ℝ) / 40 ≤ 1 / 32) x 0
  rw [sub_zero, show phase 0 = 1 by simp [phase]] at hc
  have he : ‖e p - 1‖ ^ 2 = 2 - 2 * (e p).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Product.e_norm,
      Complex.normSq_one, map_one, mul_one]
    ring
  have hb := norm_sub_le_norm_sub_add_norm_sub (e p) (phase x) 1
  rw [norm_sub_rev (e p) (phase x)] at hb
  linarith only [he, hc, pow_le_pow_left₀ (norm_nonneg _) hb 2,
    sq_nonneg (‖phase x - e p‖ - ‖phase x - 1‖)]

/-- Mean real part of the fitted Q frequencies. -/
theorem fitted_mean (D : ZMod M → ZMod M → ℝ) (Q : ZMod M → Phase)
    {ξ q : ℝ} (hξ : ξ ≤ 1 / 1000) (hq : 0 ≤ q) (hq' : q ≤ 1 / 10^6)
    (hc : (𝔼 n, 𝔼 t, bad (Near (1 / 40) (D n t))) ≤ ξ)
    (hd : (𝔼 n, 𝔼 t, ‖phase (D n t) - e (Q n)‖^2) ≤ (4 * q)^2) :
    9 / 10 < (𝔼 n, (e (Q n)).re) := by
  have he := expect_le_expect (s := univ) fun n _ =>
    expect_le_expect (s := univ) fun t _ => pointwise (D n t) (Q n)
  simp only [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect] at he
  have hh := pow_le_pow_left₀ hq hq' 2
  linarith only [he, hξ, hc, hd, hh]

theorem perturbation {wh wj u v : ℝ} (x : Phase)
    (hh : |wh| < 1 / 200) (hj : |wj| < 1 / 200) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    (e x).re - 1 / 10 ≤ (e (x + ((-wh * u + wj * v : ℝ) : Phase))).re := by
  let d := -wh * u + wj * v
  have hd : Near (1/100) d := by
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, sub_zero]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_neg]
    have h₁ := mul_le_mul hh.le hu (abs_nonneg u) (by norm_num)
    have h₂ := mul_le_mul hj.le hv (abs_nonneg v) (by norm_num)
    linarith only [h₁, h₂]
  have hsmall := Probe.chord hd (by norm_num)
  have he : e (d : Phase) = phase d := by
    simp only [Product.e, AddCircle.toCircle_apply_mk, div_one, phase]
  have hb : ‖e x - e (x + (d : Phase))‖ ≤ 1 / 10 := by
    rw [Product.e_add, he, norm_sub_rev, ← mul_sub_one, norm_mul, Product.e_norm, one_mul]
    linarith only [hsmall]
  have hb' := le_trans (Complex.re_le_norm _) hb
  rw [Complex.sub_re] at hb'
  change (e x).re - 1 / 10 ≤ (e (x + (d : Phase))).re
  linarith only [hb']

/-- H.2(iii), from the 0.9 mean bound to the exact input to B.2. -/
theorem corrected_mean {wh wj : ℝ} {s0 si : ZMod M → ℝ} {Q : ZMod M → Phase}
    (hh : |wh| < 1 / 200) (hj : |wj| < 1 / 200)
    (h0 : ∀ n, |s0 n| ≤ 1) (hi : ∀ n, |si n| ≤ 1) (hQ : 9 / 10 < (𝔼 n, (e (Q n)).re)) :
    4 / 5 * (M : ℝ) < ‖∑ n, e (corrected wh wj Q s0 si n)‖ := by
  have h := expect_le_expect (s := univ) fun n _ =>
    perturbation (Q n) hh hj (h0 n) (hi n)
  rw [expect_sub_distrib, Fintype.expect_const] at h
  have hc : 4 / 5 < (𝔼 n, (e (corrected wh wj Q s0 si n)).re) := by
    unfold corrected
    linarith only [hQ, h]
  have hm : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, lt_div_iff₀ hm] at hc
  refine lt_of_lt_of_le hc ?_
  simpa only [Complex.re_sum] using Complex.re_le_norm (∑ n, e (corrected wh wj Q s0 si n))

/-- Obtain the corrected mean from a fitted probe and the actual angle-test
failure. The condition χ(n)(1) = e(Q(n)) simply identifies its frequency. -/
theorem from_fit (f : ZMod M → ZMod M → ℝ) (γ : ZMod M → ℂ)
    (χ : ZMod M → AddChar (ZMod M) ℂ) (Q : ZMod M → Phase)
    {wh wj ξ : ℝ} {s0 si : ZMod M → ℝ}
    (hχ : ∀ n, χ n 1 = e (Q n))
    (hh : |wh| < 1 / 200) (hj : |wj| < 1 / 200)
    (h0 : ∀ n, |s0 n| ≤ 1) (hi : ∀ n, |si n| ≤ 1)
    (hξ : 0 ≤ ξ) (hq : Probe.q ξ ≤ 1 / 10^6)
    (hfit : (𝔼 n, Fourier.err (phase ∘ f n) (γ n) (χ n)) ≤ (2 * Probe.q ξ)^2)
    (hc : (𝔼 n, 𝔼 t, bad (Near (1 / 40) (f n (t + 1) - f n t))) ≤ ξ) :
    4 / 5 * (M : ℝ) < ‖∑ n, e (corrected wh wj Q s0 si n)‖ := by
  have hδ : 0 < Coefficient.delta := by norm_num [Coefficient.delta, Coefficient.mesh]
  have hq₀ : 0 ≤ Probe.q ξ := by
    unfold Probe.q
    linarith only [hδ, Real.sqrt_nonneg ξ]
  have hξ' : ξ ≤ 1 / 1000 := by
    have h₁ : Real.sqrt ξ ≤ 1 / 100 := by
      unfold Probe.q at hq
      linarith only [hq, hδ]
    linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg ξ) h₁ 2, Real.sq_sqrt hξ]
  have hd := Probe.derivative_mean (fun n => phase ∘ f n) γ χ 1 (Probe.q ξ)
    (fun _ _ => Probe.phase_norm _) hfit
  apply corrected_mean hh hj h0 hi
  apply fitted_mean (fun n t => f n (t + 1) - f n t) Q hξ' hq₀ hq hc
  simpa only [Function.comp_apply, Probe.phase_sub, hχ] using hd

/-- A single decoded product gate. The inputs for Q are the three rounded
tables, their measured three-probe and angle tests, a maximizing character
at each slice, and the two fitted frequency comparisons using the reported
exponents. The inputs for the other coordinates are the separate lift and
frequency bounds. Neither a corrected mean nor true carries are assumed. -/
theorem product_from_probe (f g h : ZMod M → ZMod M → ℝ)
    (χ : ZMod M → AddChar (ZMod M) ℂ) (Q : Valuation.Charts M Phase)
    {wh wj w0 wi a0 ai ξ : ℝ} {s0 si b0 bi : Valuation.Charts M ℝ}
    {B : Valuation.Reports M}
    (hχ : ∀ n, χ n 1 = e (Q.x n))
    (hmax : ∀ n ψ, ‖Fourier.coeff (phase ∘ h n) ψ‖ ≤ ‖Fourier.coeff (phase ∘ h n) (χ n)‖)
    (hξ : 0 ≤ ξ) (hq : Probe.q ξ ≤ 1 / 10^6)
    (hprobe : Probe.tripleFailure f g h ≤ ξ)
    (hangle : (𝔼 n, 𝔼 t, bad (Near (1 / 40) (f n (t + 1) - f n t))) ≤ ξ)
    (h0 : Carry.Estimates (Probe.q ξ) w0 a0 s0 b0)
    (hi : Carry.Estimates (Probe.q ξ) wi ai si bi)
    (hr : Carry.Rounding B b0 bi a0 ai)
    (hs : (failures (Carry.FittedSum B wh wj Q) : ℝ) ≤ 200 * (Probe.q ξ)^2 * (M : ℝ)^2)
    (ht : (failures (Carry.FittedStep B wh wj Q) : ℝ) ≤ 200 * (Probe.q ξ)^2 * M)
    (hl0 : ∀ n, |s0.x n| ≤ 1) (hli : ∀ n, |si.x n| ≤ 1)
    (hh : |wh| < 1 / 200) (hj : |wj| < 1 / 200)
    (hw : |w0| < 1 / 200) (hw' : |wi| < 1 / 200) :
    wh * w0 = wi * wj := by
  obtain ⟨γ, _, hfit⟩ := Probe.fit_rounded f g h hprobe χ hmax
  have hm := from_fit f γ χ Q.x hχ hh hj hl0 hli hξ hq hfit hangle
  have hδ : 0 < Coefficient.delta := by norm_num [Coefficient.delta, Coefficient.mesh]
  have hq₀ : 0 ≤ Probe.q ξ := by
    unfold Probe.q
    linarith only [hδ, Real.sqrt_nonneg ξ]
  exact Carry.product_of_reports h0 hi hq₀ hq hr hs ht hh hj hw hw' hm

end LinearTest.CorrectedMean
