import LinearTest.Valuation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Decoded product gates

The last soundness argument in B.2 (= accompanying Lemma 3.2). This file
starts with the frequency bounds, true-carry identities and mean estimate
from H.2 and proves the exact *real* product. All congruences use ℝ/ℤ.
-/
noncomputable section

namespace LinearTest.Product
open Finset
open LinearTest.Valuation (Charts sumCarry stepCarry)

/-- The target group of phases, in turns. -/
abbrev Phase := AddCircle (1 : ℝ)

/-- The manuscript's e(x) = exp(2πix). -/
def e (x : Phase) : ℂ := (x.toCircle : ℂ)

theorem e_add (x y : Phase) : e (x + y) = e x * e y := by
  simp only [e, AddCircle.toCircle_add, Circle.coe_mul]

theorem e_norm (x : Phase) : ‖e x‖ = 1 := Circle.norm_coe _

theorem e_eq_one {x : Phase} (h : e x = 1) : x = 0 := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Circle.ext
  simpa only [AddCircle.toCircle_zero, Circle.coe_one] using h

section Mean

variable {G : Type*} [Fintype G]

/-- Changing a unit phase on one input costs at most two in the sum. -/
theorem sum_perturbation (a b : G → Phase) :
    ‖(∑ x, e (a x)) - ∑ x, e (b x)‖ ≤ 2 * (failures (fun x => a x = b x) : ℝ) := by
  classical
  rw [← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ x, (if ¬ a x = b x then (1 : ℝ) else 0) * 2 := by
      apply sum_le_sum
      intro x _
      by_cases hx : a x = b x
      · simp [hx]
      · rw [if_pos hx, one_mul]
        have h := norm_sub_le (e (a x)) (e (b x))
        rw [e_norm, e_norm] at h
        linarith only [h]
    _ = _ := by
      rw [← sum_mul, sum_boole, mul_comm]
      simp only [failures, card_filter]
      congr 2
      apply sum_congr rfl
      intro x _
      by_cases h : a x = b x <;> simp [h]

variable [AddCommGroup G]

/-- Orthogonality by translating the finite sum. -/
theorem zero_slope (z : Phase) (H : G →+ Phase)
    (h : (∑ x, e (z + H x)) ≠ 0) (s : G) : H s = 0 := by
  apply e_eq_one
  apply mul_left_cancel₀ h
  rw [mul_one, sum_mul]
  calc
    _ = ∑ x, e (z + H (x + s)) := by
      apply sum_congr rfl
      intro x _
      rw [map_add, ← add_assoc, e_add (z + H x) (H s)]
    _ = _ := Equiv.sum_comp (Equiv.addRight s) (fun x => e (z + H x))

/-- The fitted affine function is constant if its agreement exceeds 2/3
and the original mean has magnitude greater than 4/5. -/
theorem constant_fit (a : G → Phase) (z : Phase) (H : G →+ Phase)
    (hmean : 4 / 5 * (Fintype.card G : ℝ) < ‖∑ x, e (a x)‖)
    (hfit : 3 * failures (fun x => a x = z + H x) < Fintype.card G) :
    ∀ x, H x = 0 := by
  apply zero_slope z H
  intro he
  have h := sum_perturbation a (fun x => z + H x)
  rw [he, sub_zero] at h
  have h' : 3 * (failures (fun x => a x = z + H x) : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast hfit
  linarith only [hmean, h, h', Nat.cast_nonneg (α := ℝ) (Fintype.card G)]

/-- A valid step inside the constant set, without assuming the additive
correction is already constant. -/
theorem good_step (s : G) (a b c : G → Phase) (S : G × G → Prop) (T : G → Prop)
    (hadd : ∀ p, S p → a p.1 + b p.2 = c (p.1 + p.2))
    (hmean : 4 / 5 * (Fintype.card G : ℝ) < ‖∑ x, e (a x)‖)
    (hs : 6 * failures S < Fintype.card G * Fintype.card G)
    (ht : 4 * failures S + failures T * Fintype.card G < Fintype.card G * Fintype.card G) :
    ∃ n, T n ∧ a (n + s) = a n := by
  let A := fun p : G × G => a p.1 + b p.2 = c (p.1 + p.2)
  have hA : failures A ≤ failures S := failures_mono hadd
  have hb : 6 * failures A < Fintype.card G * Fintype.card G := by omega
  obtain ⟨H, z, hH⟩ := sum_stability a b c hb
  change failures (fun x => a x = z + H x) * Fintype.card G ≤ 2 * failures A at hH
  have hzero : ∀ x, H x = 0 := by
    apply constant_fit a z H hmean
    apply Nat.lt_of_mul_lt_mul_right (a := Fintype.card G)
    rw [Nat.mul_assoc]
    omega
  simp only [hzero, add_zero] at hH
  let P := fun n => a n = z
  change failures P * Fintype.card G ≤ 2 * failures A at hH
  have hg : failures P + failures (fun n => P (n + s)) + failures T < Fintype.card G := by
    rw [show failures (fun n => P (n + s)) = failures P from failures_equiv (Equiv.addRight s) P]
    apply Nat.lt_of_mul_lt_mul_right (a := Fintype.card G)
    rw [Nat.add_mul, Nat.add_mul]
    omega
  obtain ⟨n, h₁, h₂, hn⟩ := exists_good_three hg
  exact ⟨n, hn, Eq.trans h₂ (Eq.symm h₁)⟩

end Mean

variable {M : ℕ}

/-- The corrected phase D = pQ - wh s0 + wj si. -/
def corrected (wh wj : ℝ) (Q : ZMod M → Phase) (s0 si : ZMod M → ℝ)
    (z : ZMod M) : Phase :=
  Q z + ((-wh * s0 z + wj * si z : ℝ) : Phase)

/-- Fitted sum identity with the true integral carries. -/
def SumRow (wh wj : ℝ) (Q : Charts M Phase) (s0 si : Charts M ℝ)
    (p : ZMod M × ZMod M) : Prop :=
  ∃ c0 ci : ℤ, sumCarry s0 p.1 p.2 = c0 ∧ sumCarry si p.1 p.2 = ci ∧
    Q.s (p.1 + p.2) - Q.x p.1 - Q.y p.2 = ((-(c0 : ℝ) * wh + (ci : ℝ) * wj : ℝ) : Phase)

/-- Fitted step identity with the true integral carries. -/
def StepRow (wh wj w0 wi : ℝ) (Q : Charts M Phase) (s0 si : Charts M ℝ)
    (n : ZMod M) : Prop :=
  ∃ c0 ci : ℤ, stepCarry s0 w0 n = c0 ∧ stepCarry si wi n = ci ∧
    Q.x (n + 1) - Q.x n = ((-(c0 : ℝ) * wh + (ci : ℝ) * wj : ℝ) : Phase)

theorem SumRow.additive {wh wj : ℝ} {Q : Charts M Phase} {s0 si : Charts M ℝ}
    {p : ZMod M × ZMod M} (h : SumRow wh wj Q s0 si p) :
    corrected wh wj Q.x s0.x si.x p.1 + corrected wh wj Q.y s0.y si.y p.2 =
      corrected wh wj Q.s s0.s si.s (p.1 + p.2) := by
  obtain ⟨c0, ci, h0, hi, hq⟩ := h
  have hreal :
      -wh * s0.s (p.1 + p.2) + wj * si.s (p.1 + p.2) =
        (-wh * s0.x p.1 + wj * si.x p.1) + (-wh * s0.y p.2 + wj * si.y p.2) -
          (-(c0 : ℝ) * wh + (ci : ℝ) * wj) := by
    rw [← h0, ← hi, sumCarry, sumCarry]
    ring
  unfold corrected
  rw [hreal, AddCircle.coe_sub, AddCircle.coe_add _ (-wh * s0.x p.1 + wj * si.x p.1), ← hq]
  abel

theorem StepRow.increment {wh wj w0 wi : ℝ} {Q : Charts M Phase} {s0 si : Charts M ℝ}
    {n : ZMod M} (h : StepRow wh wj w0 wi Q s0 si n) :
    corrected wh wj Q.x s0.x si.x (n + 1) - corrected wh wj Q.x s0.x si.x n =
      ((-wh * w0 + wj * wi : ℝ) : Phase) := by
  obtain ⟨c0, ci, h0, hi, hq⟩ := h
  have hreal :
      -wh * s0.x (n + 1) + wj * si.x (n + 1) =
        (-wh * s0.x n + wj * si.x n) + (-wh * w0 + wj * wi) -
          (-(c0 : ℝ) * wh + (ci : ℝ) * wj) := by
    rw [← h0, ← hi, stepCarry, stepCarry]
    ring
  unfold corrected
  rw [hreal, AddCircle.coe_sub, AddCircle.coe_add, ← hq]
  abel

/-- There is no nonzero integral discrepancy of absolute value less than one. -/
theorem lift_zero {u : ℝ} (hu : |u| < 1) (hz : (u : Phase) = 0) : u = 0 := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  rw [zsmul_eq_mul, mul_one] at hk
  rw [← hk] at hu ⊢
  obtain ⟨hl, hr⟩ := abs_lt.mp hu
  have hl' : -1 < k := by exact_mod_cast hl
  have hr' : k < 1 := by exact_mod_cast hr
  have hk' : k = 0 := by omega
  rw [hk', Int.cast_zero]

/-- Local lifting for scalar zero, equality and additive gate discrepancies
with at most three signed terms. Set unused terms to zero. -/
theorem lift_add {x y z : ℝ} (hx : |x| < 1 / 200) (hy : |y| < 1 / 200)
    (hz : |z| < 1 / 200) (h : (x : Phase) + (y : Phase) = (z : Phase)) :
    x + y = z := by
  apply sub_eq_zero.mp
  apply lift_zero
  · exact lt_of_le_of_lt (abs_sub _ _) (by linarith [abs_add_le x y])
  · rw [AddCircle.coe_sub, AddCircle.coe_add, h, sub_self]

theorem lift_product {wh wj w0 wi : ℝ}
    (hh : |wh| < 1 / 200) (hj : |wj| < 1 / 200)
    (h0 : |w0| < 1 / 200) (hi : |wi| < 1 / 200)
    (h : ((-wh * w0 + wj * wi : ℝ) : Phase) = 0) :
    wh * w0 = wi * wj := by
  have hs : |-wh * w0 + wj * wi| < 1 := by
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_neg]
    have h₁ := mul_le_mul hh.le h0.le (abs_nonneg w0) (by norm_num)
    have h₂ := mul_le_mul hj.le hi.le (abs_nonneg wi) (by norm_num)
    linarith only [h₁, h₂]
  linarith only [lift_zero hs h]

variable [NeZero M]

/-- The post-H.2 product identity with exact failure counts. -/
theorem product_counts {wh wj w0 wi : ℝ} {Q : Charts M Phase} {s0 si : Charts M ℝ}
    (hh : |wh| < 1 / 200) (hj : |wj| < 1 / 200)
    (h0 : |w0| < 1 / 200) (hi : |wi| < 1 / 200)
    (hmean : 4 / 5 * (M : ℝ) < ‖∑ n, e (corrected wh wj Q.x s0.x si.x n)‖)
    (hs : 6 * failures (SumRow wh wj Q s0 si) < M * M)
    (ht : 4 * failures (SumRow wh wj Q s0 si) +
      failures (StepRow wh wj w0 wi Q s0 si) * M < M * M) :
    wh * w0 = wi * wj := by
  obtain ⟨n, hn, he⟩ := good_step 1
    (corrected wh wj Q.x s0.x si.x) (corrected wh wj Q.y s0.y si.y)
    (corrected wh wj Q.s s0.s si.s) (SumRow wh wj Q s0 si) (StepRow wh wj w0 wi Q s0 si)
    (fun _ h => SumRow.additive h) (by rwa [ZMod.card]) (by rwa [ZMod.card]) (by rwa [ZMod.card])
  have h := StepRow.increment hn
  rw [he, sub_self] at h
  exact lift_product hh hj h0 hi h.symm

/-- B.2 after the H.2 estimates. The scalar base has one slice. The mean and
the two error probabilities are written with their denominators cleared. -/
theorem product_identity {wh wj w0 wi q : ℝ} {Q : Charts M Phase} {s0 si : Charts M ℝ}
    (hh : |wh| < 1 / 200) (hj : |wj| < 1 / 200)
    (h0 : |w0| < 1 / 200) (hi : |wi| < 1 / 200)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 10^6)
    (hmean : 4 / 5 * (M : ℝ) < ‖∑ n, e (corrected wh wj Q.x s0.x si.x n)‖)
    (hs : (failures (SumRow wh wj Q s0 si) : ℝ) ≤ 11000 * q^2 * (M : ℝ)^2)
    (ht : (failures (StepRow wh wj w0 wi Q s0 si) : ℝ) ≤ 7500 * q^2 * M) :
    wh * w0 = wi * wj := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hq2 : q^2 ≤ (1 / 10^6 : ℝ)^2 := pow_le_pow_left₀ hq hq' 2
  have hqM := mul_le_mul_of_nonneg_right hq2 (sq_nonneg (M : ℝ))
  have htM := mul_le_mul_of_nonneg_right ht hm.le
  apply product_counts (Q := Q) (s0 := s0) (si := si) hh hj h0 hi hmean
  · have h : 6 * (failures (SumRow wh wj Q s0 si) : ℝ) < (M : ℝ) * M := by
      linarith only [hs, hqM, pow_pos hm 2]
    exact_mod_cast h
  · have h : 4 * (failures (SumRow wh wj Q s0 si) : ℝ) +
        (failures (StepRow wh wj w0 wi Q s0 si) : ℝ) * M < (M : ℝ) * M := by
      linarith only [hs, htM, hqM, pow_pos hm 2]
    exact_mod_cast h

/-- Division by a nonzero physical unit decodes an ordinary product. -/
theorem decode_product {wh wj w0 wi : ℝ} (h0 : w0 ≠ 0) (h : wh * w0 = wi * wj) :
    wh / w0 = (wi / w0) * (wj / w0) := by
  rw [div_mul_div_comm, ← h, mul_div_mul_right _ _ h0]

end LinearTest.Product
