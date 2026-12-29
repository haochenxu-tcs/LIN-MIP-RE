import LinearTest.Frequency
import Mathlib.Data.Fin.VecNotation

/-!
# Exact scalar gates from rounded probes

H.2(iii) / A.2(iii), zero, equality and addition. A fitted scalar
collects exactly the estimates already proved by scalar_decode.
-/

noncomputable section
namespace LinearTest.Probe

open Finset Fourier
open Coefficient (Near delta)
open scoped BigOperators Classical ComplexConjugate

variable {M : ℕ} [NeZero M] {ξ : ℝ}

def ScalarFit (ξ : ℝ) (f : ZMod M → ℝ) (w : ℝ) : Prop :=
  |w| < 1 / 200 ∧ ∃ (γ : ℂ) (χ : AddChar (ZMod M) ℂ), ‖γ‖ = 1 ∧
    χ 1 = phase w ∧ err (phase ∘ f) γ χ ≤ (2 * q ξ)^2

theorem scalar_fit_of_tests (a b c : ZMod M → ℝ) (u : ℝ) (χ : AddChar (ZMod M) ℂ)
    (hm : ∀ ψ, ‖coeff (phase ∘ c) ψ‖ ≤ ‖coeff (phase ∘ c) χ‖)
    (htriple : (𝔼 t, 𝔼 v, bad (Near (10 * delta) (c (t + v) - a t - b v))) ≤ ξ)
    (hstep : (𝔼 t, bad (Near (10 * delta) (a (t + 1) - a t - u))) ≤ ξ)
    (hu : |u| ≤ 1 / 220) (hsmall : q ξ ≤ 1 / 10^6) :
    ScalarFit ξ a (readout χ u) := by
  obtain ⟨_, _, ⟨γ, hγ, he⟩, _, hw, _⟩ := scalar_decode a b c u χ hm htriple hstep hu hsmall
  refine ⟨hw, γ, χ, hγ, ?_, he⟩
  rw [slope_one, readout, Lift.phase_nearest]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [← zero_sub, phase_sub, show phase 0 = 1 by simp [phase], one_div,
    Complex.inv_eq_conj (phase_norm _)]

theorem ScalarFit.neg {f : ZMod M → ℝ} {w : ℝ} (h : ScalarFit ξ f w) :
    ScalarFit ξ (fun t => -f t) (-w) := by
  obtain ⟨hw, γ, χ, hγ, hχ, hfit⟩ := h
  refine ⟨by rwa [abs_neg], conj γ, -χ, by rwa [Complex.norm_conj], ?_, ?_⟩
  · rw [AddChar.neg_apply, AddChar.map_neg_eq_conj, hχ, phase_neg]
  · refine le_trans (le_of_eq ?_) hfit
    apply expect_congr rfl
    intro t _
    simp only [Function.comp_apply, phase_neg, AddChar.neg_apply, AddChar.map_neg_eq_conj,
      ← map_mul, ← map_sub, Complex.norm_conj]

theorem scalar_comparison {n : ℕ} (f : Fin n → ZMod M → ℝ) (w : Fin n → ℝ)
    (hn : n ≤ 7) (hsmall : q ξ ≤ 1 / 10^6)
    (hfit : ∀ i, ScalarFit ξ (f i) (w i))
    (hcheck : (𝔼 t, bad (Near (10 * delta) (∑ i, f i t))) ≤ ξ) :
    ∑ i, w i = 0 := by
  choose γ χ hγ hχ he using fun i => (hfit i).2
  have hh := seven_factor (fun _ : Unit => f) (fun _ => γ) (fun _ => χ) (ξ := ξ)
    (by rwa [Fintype.card_fin]) (fun _ => hγ)
    (fun i => by rw [Fintype.expect_const]; exact he i)
    (by rw [Fintype.expect_const]; exact hcheck)
  rw [Fintype.expect_const] at hh
  have hz : (∑ i, χ i) = 0 := by
    by_contra h
    rw [bad, if_neg h] at hh
    have hd : 0 < delta := by norm_num [delta, Coefficient.mesh]
    have hq : 0 ≤ q ξ := by unfold q; positivity
    linarith only [hh, pow_le_pow_left₀ hq hsmall 2]
  apply Product.lift_zero
  · refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    have hb : ∑ i, |w i| ≤ ∑ _ : Fin n, (1 : ℝ) / 200 :=
      sum_le_sum fun i _ => (hfit i).1.le
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    have hn' : (n : ℝ) ≤ 7 := by exact_mod_cast hn
    linarith only [hn', hb]
  · rw [← phase_mod_one, phase_sum]
    have ht := DFunLike.congr_fun hz (1 : ZMod M)
    simpa only [AddChar.sum_apply, AddChar.zero_apply, hχ] using ht

variable {a b c : ZMod M → ℝ} {u v w : ℝ}

theorem zero_gate (ha : ScalarFit ξ a u) (hsmall : q ξ ≤ 1 / 10^6)
    (hcheck : (𝔼 t, bad (Near (10 * delta) (a t))) ≤ ξ) : u = 0 := by
  simpa using scalar_comparison (n := 1) (fun _ => a) (fun _ => u) (by decide) hsmall
    (fun _ => ha) (by simpa using hcheck)

theorem equality_gate (ha : ScalarFit ξ a u) (hb : ScalarFit ξ b v)
    (hsmall : q ξ ≤ 1 / 10^6)
    (hcheck : (𝔼 t, bad (Near (10 * delta) (a t - b t))) ≤ ξ) : u = v := by
  have h := scalar_comparison ![a, fun t => -b t] ![u, -v] (by decide) hsmall
    (by intro i; fin_cases i; exact ha; exact hb.neg)
    (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hcheck)
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using h

theorem addition_gate (ha : ScalarFit ξ a u) (hb : ScalarFit ξ b v) (hc : ScalarFit ξ c w)
    (hsmall : q ξ ≤ 1 / 10^6)
    (hcheck : (𝔼 t, bad (Near (10 * delta) (c t - (a t + b t)))) ≤ ξ) : w = u + v := by
  have h := scalar_comparison ![c, fun t => -a t, fun t => -b t] ![w, -u, -v] (by decide)
    hsmall (by intro i; fin_cases i; exact hc; exact ha.neg; exact hb.neg)
    (by simpa [Fin.sum_univ_three, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hcheck)
  rw [Fin.sum_univ_three] at h
  change w + -u + -v = 0 at h
  linarith

end LinearTest.Probe
