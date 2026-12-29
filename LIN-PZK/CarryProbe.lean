import Carry
import LinearTest.Scalar

/-!
# From scalar probes to exact carry identities (Lemma 3.3)

A physical value is 1024 times its fitted cyclic frequency. The scale
and radix probes are shared. The digit probes need only be fitted with
high probability under their actual marginals. At each good tuple of
addresses the comparison is tested over the common internal root.
-/

noncomputable section
namespace PZK.Carry
open LinearTest LinearTest.Probe Finset
open Coefficient (Near delta)
open scoped Classical BigOperators

variable {L M : ℕ} [NeZero L] [NeZero M] {ξ : ℝ}
variable {Ω : Type*} [Fintype Ω]

def Fit (ξ : ℝ) (f : ZMod M → ℝ) (v : ℝ) := ScalarFit ξ f (v / 1024)

def comparison (f g h r : ZMod M → ℝ) (k : ℕ) : ℝ :=
  𝔼 t, bad (Near (10 * delta) (f t + g t - h t - (k:ℝ) * r t))

/-- Includes wraparound and no-carry cases. The latter does not use
any property of the fourth probe in the actual comparison. -/
theorem exact_comparison {f g h r : ZMod M → ℝ} {u v w D : ℝ} {k : ℕ}
    (hk : k ≤ 1) (hsmall : q ξ ≤ 1 / 10^6)
    (hf : Fit ξ f u) (hg : Fit ξ g v) (hh : Fit ξ h w) (hr : Fit ξ r D)
    (hc : comparison f g h r k ≤ ξ) : u + v = w + (k : ℝ) * D := by
  unfold Fit at *
  unfold comparison at hc
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · have he := scalar_comparison ![f, g, fun x => -h x]
      ![u / 1024, v / 1024, -(w / 1024)] (by decide) hsmall
      (by intro i; fin_cases i; exact hf; exact hg; exact hh.neg)
      (by simpa [Fin.sum_univ_three, sub_eq_add_neg] using hc)
    rw [Fin.sum_univ_three] at he
    change u / 1024 + v / 1024 + -(w / 1024) = 0 at he
    rw [Nat.cast_zero,zero_mul,add_zero]
    linarith
  · have he := scalar_comparison ![f, g, fun x => -h x, fun x => -r x]
      ![u / 1024, v / 1024, -(w / 1024), -(D / 1024)] (by decide) hsmall
      (by intro i; fin_cases i; exact hf; exact hg; exact hh.neg; exact hr.neg)
      (by simpa [Fin.sum_univ_four, sub_eq_add_neg] using hc)
    rw [Fin.sum_univ_four] at he
    change u / 1024 + v / 1024 + -(w / 1024) + -(D / 1024) = 0 at he
    rw [Nat.cast_one,one_mul]
    linarith

theorem carry_le_one (a c : ZMod L) : carry a c ≤ 1 := by
  have ha := a.val_lt
  have hc := c.val_lt
  unfold carry
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (NeZero.pos L)).mpr (by omega))

theorem increment_le_one (a : ZMod L) : (a.val+1) / L ≤ 1 := by
  have ha := a.val_lt
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (NeZero.pos L)).mpr (by omega))

private theorem miss_le {P : Prop} {x : ℝ} (h : 0 ≤ x) (g : x < 1 → P) : miss P ≤ x := by
  by_cases hP : P
  · rw [miss,if_pos hP]
    exact h
  · rw [miss,if_neg hP]
    exact le_of_not_gt (fun hx => hP (g hx))

/-- Markov's inequality pointwise on a fixed tuple of addresses.
The four probes use the same internal sampling coordinate. -/
theorem comparison_bound {f g h r : ZMod M → ℝ} {u v w D : ℝ} {k : ℕ}
    (hk : k ≤ 1) (hξ : 0 < ξ) (hsmall : q ξ ≤ 1 / 10^6) (hr : Fit ξ r D) :
    miss (u + v = w + (k : ℝ) * D) ≤
      miss (Fit ξ f u) + miss (Fit ξ g v) + miss (Fit ξ h w) + comparison f g h r k / ξ := by
  have h₁ := miss_nonneg (Fit ξ f u)
  have h₂ := miss_nonneg (Fit ξ g v)
  have h₃ := miss_nonneg (Fit ξ h w)
  have h₄ : 0 ≤ comparison f g h r k / ξ :=
    div_nonneg (expect_nonneg fun _ _ => miss_nonneg _) hξ.le
  apply miss_le (by linarith)
  intro ht
  apply exact_comparison hk hsmall (miss_lt (by linarith)) (miss_lt (by linarith))
    (miss_lt (by linarith)) hr
  exact (div_lt_one hξ).mp (by linarith) |>.le

variable (Z : ZMod L → ZMod M → ℝ) (U R : ZMod M → ℝ)
variable (z : ZMod L → ℝ) (d D : ℝ)

def fitError (ξ : ℝ) (Z : ZMod L → ZMod M → ℝ) (z : ZMod L → ℝ)
    (c : Ω → ZMod L) : ℝ := 𝔼 w, miss (Fit ξ (Z (c w)) (z (c w)))

/-- Equation (25). -/
def addProbeError (Z : ZMod L → ZMod M → ℝ) (R : ZMod M → ℝ)
    (c : Ω → ZMod L) : ℝ :=
  𝔼 w, 𝔼 a, comparison (Z a) (Z (c w)) (Z (a+c w)) R (carry a (c w))

/-- Equation (26). -/
def incProbeError (Z : ZMod L → ZMod M → ℝ) (U R : ZMod M → ℝ) : ℝ :=
  𝔼 a : ZMod L, comparison (Z a) U (Z (a+1)) R ((a.val + 1)/L)

private theorem translated_fit (ξ : ℝ) (c : ZMod L) :
    (𝔼 a, miss (Fit ξ (Z (a+c)) (z (a+c)))) = fitError ξ Z z id :=
  Fintype.expect_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

private theorem avg_div (f : Ω → ℝ) (r : ℝ) : (𝔼 w, f w / r) = (𝔼 w, f w) / r := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← sum_div, div_right_comm]

theorem incError_bound (hξ : 0 < ξ) (hsmall : q ξ ≤ 1 / 10^6)
    (hU : Fit ξ U d) (hR : Fit ξ R D) :
    incError z d D ≤ 2 * fitError ξ Z z id + incProbeError Z U R / ξ := by
  unfold incError
  apply (expect_le_expect (s := univ) fun a _ =>
    comparison_bound (f := Z a) (g := U) (h := Z (a+1)) (u := z a) (v := d) (w := z (a+1))
      (increment_le_one a) hξ hsmall hR).trans
  rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, translated_fit, avg_div,
      Fintype.expect_const, show miss (Fit ξ U d) = 0 from if_pos hU, add_zero, two_mul]
  exact le_rfl

variable [Nonempty Ω]

theorem addError_bound (c : Ω → ZMod L) (hξ : 0 < ξ) (hsmall : q ξ ≤ 1 / 10^6)
    (hR : Fit ξ R D) :
    addError z D c ≤ 2 * fitError ξ Z z id + fitError ξ Z z c + addProbeError Z R c / ξ := by
  unfold addError
  apply (expect_le_expect (s := univ) fun w _ =>
    expect_le_expect (s := univ) fun a _ =>
      comparison_bound (f := Z a) (g := Z (c w)) (h := Z (a+c w)) (u := z a) (v := z (c w))
        (w := z (a+c w)) (carry_le_one a (c w)) hξ hsmall hR).trans
  simp only [expect_add_distrib, Fintype.expect_const, translated_fit, avg_div]
  change fitError ξ Z z id + fitError ξ Z z c + fitError ξ Z z id +
    addProbeError Z R c / ξ ≤ _
  exact le_of_eq (by ring)

end PZK.Carry
