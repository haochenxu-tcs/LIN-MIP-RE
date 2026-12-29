import LinearTest.Probe
import LinearTest.Product
import LinearTest.Lift

/-!
# Cyclic frequencies and the physical unit

The character fitted by H.1 is a genuine cyclic frequency. The 1024th
power check forces that frequency times 1024 to vanish modulo one.
-/

noncomputable section
namespace LinearTest.Probe

open Finset Fourier
open Product (Phase)
open scoped BigOperators Classical

variable {M : ℕ} [NeZero M]

/-- The representative k/M of the cyclic character, 0 ≤ k < M. -/
def slope (χ : AddChar (ZMod M) ℂ) : ℝ :=
  ((AddChar.zmodAddEquiv.symm χ).val : ℝ) / M

theorem slope_frequency (χ : AddChar (ZMod M) ℂ) : Valuation.Frequency M (slope χ) := by
  refine ⟨(AddChar.zmodAddEquiv.symm χ).val, ?_⟩
  rw [slope, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

theorem slope_eval_nat (χ : AddChar (ZMod M) ℂ) (n : ℕ) :
    χ (n : ZMod M) = phase ((n : ℝ) * slope χ) := by
  let k : ZMod M := AddChar.zmodAddEquiv.symm χ
  have hk : AddChar.zmodAddEquiv k = χ := AddEquiv.apply_symm_apply _ _
  have he := AddChar.zmod_intCast M (k.val : ℤ) (n : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at he
  change χ (n : ZMod M) = phase ((n : ℝ) * ((k.val : ℝ) / M))
  rw [← hk]
  change ((AddChar.zmod M k (n : ZMod M)) : ℂ) = _
  rw [he, phase, ← mul_div_assoc (n : ℝ) (k.val : ℝ), mul_comm (n : ℝ)]

theorem slope_eval (χ : AddChar (ZMod M) ℂ) (t : ZMod M) :
    χ t = phase ((t.val : ℝ) * slope χ) := by
  simpa only [ZMod.natCast_zmod_val] using slope_eval_nat χ t.val

theorem slope_one (χ : AddChar (ZMod M) ℂ) : χ 1 = phase (slope χ) := by
  simpa only [Nat.cast_one, one_mul] using slope_eval_nat χ 1

theorem phase_nat (n : ℕ) (x : ℝ) : phase ((n : ℝ) * x) = phase x ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

theorem phase_mod_one (x : ℝ) : phase x = 1 ↔ (x : Phase) = 0 := by
  have h : Product.e (x : Phase) = phase x := by
    simp only [Product.e, AddCircle.toCircle_apply_mk, div_one, phase]
  rw [← h]
  exact ⟨Product.e_eq_one, fun hx => by rw [hx]; simp [Product.e]⟩

/-- A power check can be treated as a repeated-factor comparison,
without independence among its copies. -/
theorem power_check (n : ℕ) (f : ZMod M → ℝ) (γ : ℂ)
    (χ : AddChar (ZMod M) ℂ) {ξ : ℝ} (hγ : ‖γ‖ = 1)
    (hfit : err (phase ∘ f) γ χ ≤ (2 * q ξ)^2)
    (hcheck : (𝔼 t, bad ((((n : ℝ) * f t : ℝ) : Phase) = 0)) ≤ ξ)
    (hsmall : ((2 * (n : ℝ) + 1) * q ξ)^2 < 2) :
    (((n : ℝ) * slope χ : ℝ) : Phase) = 0 := by
  have hd : 0 < Coefficient.delta := by norm_num [Coefficient.delta, Coefficient.mesh]
  have hξ : 0 ≤ ξ := by
    refine le_trans ?_ hcheck
    exact expect_nonneg fun _ _ => by unfold bad; split <;> norm_num
  have h₁ (t : ZMod M) :
      ‖phase (f t) ^ n - 1‖^2 ≤ 4 * bad ((((n : ℝ) * f t : ℝ) : Phase) = 0) := by
    rw [← phase_nat, ← phase_mod_one]
    unfold bad
    split
    · rename_i h
      simp [h]
    · have hb := norm_sub_le (phase ((n : ℝ) * f t)) 1
      rw [phase_norm, norm_one] at hb
      linarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2]
  have h₂ := expect_le_expect (s := univ) fun t _ => h₁ t
  rw [← mul_expect] at h₂
  have h₃ : (𝔼 t, ‖phase (f t) ^ n - 1‖^2) ≤ (q ξ)^2 := by
    unfold q
    linarith only [h₂, hcheck, hξ, Real.sq_sqrt hξ,
      mul_nonneg hd.le (Real.sqrt_nonneg ξ), sq_nonneg Coefficient.delta]
  have hp := product_agreement (fun (_ : Unit) (_ : Fin n) => phase ∘ f)
    (fun _ _ => γ) (fun _ _ => χ) (q ξ)
    (fun _ _ _ => phase_norm _) (fun _ _ => hγ)
    (fun _ => by rw [Fintype.expect_const]; exact hfit)
    (by simpa only [Function.comp_apply, Fintype.expect_const, prod_const, card_univ,
      Fintype.card_fin] using h₃)
  simp only [Fintype.expect_const, sum_const, card_univ, Fintype.card_fin] at hp
  have hz : n • χ = 0 := by
    by_contra h
    rw [bad, if_neg h, mul_one] at hp
    exact (not_le_of_gt hsmall) hp
  have he := DFunLike.congr_fun hz (1 : ZMod M)
  rw [AddChar.nsmul_apply, AddChar.zero_apply, slope_one, ← phase_nat, phase_mod_one] at he
  exact he

theorem power1024 (f : ZMod M → ℝ) (γ : ℂ)
    (χ : AddChar (ZMod M) ℂ) {ξ : ℝ} (hγ : ‖γ‖ = 1)
    (hfit : err (phase ∘ f) γ χ ≤ (2 * q ξ)^2)
    (hcheck : (𝔼 t, bad (((1024 * f t : ℝ) : Phase) = 0)) ≤ ξ)
    (hsmall : q ξ ≤ 1 / 10^6) : ((1024 * slope χ : ℝ) : Phase) = 0 := by
  have hd : 0 < Coefficient.delta := by norm_num [Coefficient.delta, Coefficient.mesh]
  have hq : 0 ≤ q ξ := by unfold q; positivity
  have hs : ((2 * ((1024 : ℕ) : ℝ) + 1) * q ξ)^2 < 2 := by
    norm_num
    nlinarith [pow_le_pow_left₀ hq hsmall 2]
  have hh := power_check 1024 f γ χ hγ hfit (by simpa only [Nat.cast_ofNat] using hcheck) hs
  simpa only [Nat.cast_ofNat] using hh


/-- The fitted scalar with the representative nearest its reported bin. -/
def readout (χ : AddChar (ZMod M) ℂ) (b : ℝ) : ℝ := Lift.nearest (slope χ) b

theorem readout_frequency (χ : AddChar (ZMod M) ℂ) (b : ℝ) :
    Valuation.Frequency M (readout χ b) := by
  obtain ⟨k, hk⟩ := slope_frequency χ
  refine ⟨k - (M : ℤ) * round (slope χ - b), ?_⟩
  rw [readout, Lift.nearest, mul_sub, hk, Int.cast_sub, Int.cast_mul, Int.cast_natCast]

theorem readout_eval (χ : AddChar (ZMod M) ℂ) (b : ℝ) (t : ZMod M) :
    χ t = phase ((t.val : ℝ) * readout χ b) := by
  rw [slope_eval, phase_nat, phase_nat, readout, Lift.phase_nearest]

/-- H.2(i), scalar conclusions from the triple and derivative comparisons.
The last implication additionally uses the unit interval and power test.
All χ maximizing the last probe's Fourier coefficient are covered. -/
theorem scalar_decode (a b c : ZMod M → ℝ) (u : ℝ) (χ : AddChar (ZMod M) ℂ) {ξ : ℝ}
    (hm : ∀ ψ, ‖coeff (phase ∘ c) ψ‖ ≤ ‖coeff (phase ∘ c) χ‖)
    (htriple : (𝔼 t, 𝔼 v, bad (Coefficient.Near (10 * Coefficient.delta)
      (c (t + v) - a t - b v))) ≤ ξ)
    (hstep : (𝔼 t, bad (Coefficient.Near (10 * Coefficient.delta)
      (a (t + 1) - a t - u))) ≤ ξ)
    (hu : |u| ≤ 1 / 220) (hsmall : q ξ ≤ 1 / 10^6) :
    Valuation.Frequency M (readout χ u) ∧
    (∀ t, χ t = phase ((t.val : ℝ) * readout χ u)) ∧
    (∃ γ, ‖γ‖ = 1 ∧ err (phase ∘ a) γ χ ≤ (2 * q ξ)^2) ∧
    |readout χ u - u| ≤ 5 * q ξ / 4 ∧
    |readout χ u| < 1 / 200 ∧
    (1 / 1500 ≤ u → u ≤ 1 / 700 →
      (𝔼 t, bad (((1024 * a t : ℝ) : Phase) = 0)) ≤ ξ → readout χ u = 1 / 1024) := by
  obtain ⟨γ, hγ, hfit⟩ := fit_rounded (fun _ : Unit => a) (fun _ => b) (fun _ => c)
    (ξ := ξ) (by rw [tripleFailure, Fintype.expect_const]; exact htriple) (fun _ => χ)
    (fun _ => hm)
  have hl := lift_mean (fun _ : Unit => a) γ (fun _ => χ) 1 (fun _ => u) hfit
    (by rw [Fintype.expect_const]; exact hstep)
  rw [Fintype.expect_const, slope_one, norm_sub_rev] at hl
  have hd : 0 < Coefficient.delta := by norm_num [Coefficient.delta, Coefficient.mesh]
  have hq : 0 ≤ q ξ := by unfold q; positivity
  have hc : ‖phase (slope χ) - phase u‖ ≤ 5 * q ξ :=
    (le_abs_self _).trans ((sq_le_sq.mp hl).trans_eq (abs_of_nonneg (by positivity)))
  have hf : err (phase ∘ a) (γ ()) χ ≤ (2 * q ξ)^2 := by
    simpa only [Fintype.expect_eq_sum_div_card, Fintype.card_unit, Nat.cast_one, div_one,
      Fintype.sum_unique] using hfit
  refine ⟨readout_frequency χ u, readout_eval χ u, ⟨γ (), hγ (), hf⟩,
    Lift.scalar hc, Lift.scalar_range hc hsmall hu, ?_⟩
  intro h₁ h₂ hp
  exact Lift.physical_unit hc hsmall h₁ h₂ (power1024 a (γ ()) χ (hγ ()) hf hp hsmall)


/-- A chart probe with a derivative comparison. The lift is chosen
nearest its reported bin even on failed slices. The same fit controls
both the average probe error and the outlier count. -/
theorem chart_decode (a b c : ZMod M → ZMod M → ℝ) (u : ZMod M → ℝ)
    (χ : ZMod M → AddChar (ZMod M) ℂ) {ξ : ℝ}
    (hm : ∀ x ψ, ‖coeff (phase ∘ c x) ψ‖ ≤ ‖coeff (phase ∘ c x) (χ x)‖)
    (htriple : tripleFailure a b c ≤ ξ)
    (hstep : (𝔼 x, 𝔼 t, bad (Coefficient.Near (10 * Coefficient.delta)
      (a x (t + 1) - a x t - u x))) ≤ ξ)
    (hu : ∀ x, |u x| ≤ 1 / 2) :
    (∀ x, Valuation.Frequency M (readout (χ x) (u x))) ∧
    (∀ x t, χ x t = phase ((t.val : ℝ) * readout (χ x) (u x))) ∧
    (∃ γ : ZMod M → ℂ, (∀ x, ‖γ x‖ = 1) ∧
      (𝔼 x, err (phase ∘ a x) (γ x) (χ x)) ≤ (2 * q ξ)^2) ∧
    (∀ x, |readout (χ x) (u x)| ≤ 1) ∧
    (failures (Carry.Near (fun x => readout (χ x) (u x)) u) : ℝ) ≤ 1600 * (q ξ)^2 * M := by
  obtain ⟨γ, hγ, hfit⟩ := fit_rounded a b c htriple χ hm
  have hl := lift_mean a γ χ 1 u hfit hstep
  refine ⟨fun x => readout_frequency _ _, fun x => readout_eval _ _, ⟨γ, hγ, hfit⟩,
    fun x => Lift.nearest_bounded (hu x), ?_⟩
  refine Lift.outliers (fun x => slope (χ x)) u ?_
  simpa only [slope_one, norm_sub_rev (phase (u _))] using hl

end LinearTest.Probe
