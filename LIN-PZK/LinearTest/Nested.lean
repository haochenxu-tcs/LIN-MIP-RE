import LinearTest.Valuation

/-!
# Nested arithmetic tests, counting and transfer

Two steps of Proposition C.2 (= Proposition 4.2). The first is independent
of the inner test design. The second starts from decoded nonzero rationals
and the actually reported carries. No claim of Fourier decoding is made here.
-/

noncomputable section
namespace LinearTest.Valuation
open Finset

/-- Markov and a union bound over the inner tests, with counts instead of
probabilities. R is the outer root space, Z is the inner random seed, J indexes
tests, and the conditional failure threshold is 1/D for D positive.
Setting D = 10^20 gives the threshold used in C.2. -/
theorem few_bad_fibers {R Z J : Type*} [Fintype R] [Fintype Z] [Fintype J]
    (P : J → R × Z → Prop) (D : ℕ) :
    failures (fun r => ∀ j, D * failures (fun z => P j (r, z)) ≤ Fintype.card Z) *
      Fintype.card Z ≤ D * ∑ j, failures (P j) := by
  classical
  let f := fun r j => failures (fun z => P j (r, z))
  let bad := univ.filter (fun r => ¬ ∀ j, D * f r j ≤ Fintype.card Z)
  calc
    _ = ∑ _r ∈ bad, Fintype.card Z := by
      rw [sum_const, Nat.nsmul_eq_mul]
      simp only [failures, bad, f, Finset.card_filter]
    _ ≤ ∑ r ∈ bad, D * ∑ j, f r j := by
      apply sum_le_sum
      intro r hr
      obtain ⟨j, hj⟩ := not_forall.mp (mem_filter.mp hr).2
      have hle : f r j ≤ ∑ k, f r k := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
      exact le_trans (Nat.le_of_lt (lt_of_not_ge hj)) (Nat.mul_le_mul_left _ hle)
    _ ≤ ∑ r, D * ∑ j, f r j := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by
      rw [← Finset.mul_sum, sum_comm]
      simp only [failures_prod, f]

variable {M : ℕ} [NeZero M]

/-- The reported exponents need not equal the true carries. -/
structure Reports (M : ℕ) where
  sum : ZMod M × ZMod M → ℤ × ℤ
  step : ZMod M → ℤ × ℤ

/-- Both active-branch rational equations at a given outer pair, with exactly
the reported exponents. The second equation ignores the unused coordinate. -/
def DecodedRows (B : Reports M) (V : ℚˣ) (X : Charts M ℚˣ) (p : ZMod M × ZMod M) : Prop :=
  X.s (p.1 + p.2) = X.x p.1 * X.y p.2 * two ^ (-(B.sum p).1) * V ^ (B.sum p).2 ∧
  X.x (p.1 + 1) = X.x p.1 * two ^ (-(B.step p.1).1) * V ^ (B.step p.1).2

def SumAccurate (B : Reports M) (i d : Charts M ℝ) (p : ZMod M × ZMod M) : Prop :=
  sumCarry i p.1 p.2 = ((B.sum p).1 : ℝ) ∧ sumCarry d p.1 p.2 = ((B.sum p).2 : ℝ)

def StepAccurate (B : Reports M) (i d : Charts M ℝ) (wi wd : ℝ) (n : ZMod M) : Prop :=
  stepCarry i wi n = ((B.step n).1 : ℝ) ∧ stepCarry d wd n = ((B.step n).2 : ℝ)

theorem sum_failure_transfer (B : Reports M) (V : ℚˣ) (X : Charts M ℚˣ) (i d : Charts M ℝ) :
    failures (SumRow i d V X) ≤ failures (DecodedRows B V X) + failures (SumAccurate B i d) := by
  refine le_trans (failures_mono ?_) (failures_and _ _)
  intro p h
  exact ⟨(B.sum p).1, (B.sum p).2, h.2.1, h.2.2, h.1.1⟩

theorem ignored_summand (P : ZMod M → Prop) :
    failures (fun p : ZMod M × ZMod M => P p.1) = failures P * M := by
  classical
  rw [failures_prod]
  simp only [failures, card_filter, sum_mul]
  refine sum_congr rfl ?_
  intro n _
  by_cases hn : P n <;> simp [hn, ZMod.card]

theorem step_failure_transfer (B : Reports M) (V : ℚˣ) (X : Charts M ℚˣ)
    (i d : Charts M ℝ) (wi wd : ℝ) :
    failures (StepRow wi wd i d V X) * M ≤
      failures (DecodedRows B V X) + failures (StepAccurate B i d wi wd) * M := by
  rw [← ignored_summand, ← ignored_summand]
  refine le_trans (failures_mono ?_) (failures_and _ _)
  intro p h
  exact ⟨(B.step p.1).1, (B.step p.1).2, h.2.1, h.2.2, h.1.2⟩

/-- Decoded equations plus carry accuracy suffice for integrality. There is no
independence condition between the errors, and no size bound on V or X. -/
theorem decoded_integrality {B : Reports M} {V : ℚˣ} {X : Charts M ℚˣ}
    {i d : Charts M ℝ} {wi wd : ℝ} (hd : wd ≠ 0)
    (hs : 6 * (failures (DecodedRows B V X) + failures (SumAccurate B i d)) < M * M)
    (ht : 4 * (failures (DecodedRows B V X) + failures (SumAccurate B i d)) +
      (failures (DecodedRows B V X) + failures (StepAccurate B i d wi wd) * M) < M * M) :
    wi / wd = (ord V : ℝ) := by
  have h₁ := sum_failure_transfer B V X i d
  have h₂ := step_failure_transfer B V X i d wi wd
  apply soundness_counts (i := i) (d := d) (V := V) (X := X) hd <;> omega

/-- A concrete margin for C.2's last transfer. The outer carry bounds use the
constants of H.2. The 1/100 bound on decoded equation failures exhibits one
sufficient margin. It is not a prerequisite of `decoded_integrality`. -/
theorem decoded_integrality_quantitative {B : Reports M} {V : ℚˣ} {X : Charts M ℚˣ}
    {i d : Charts M ℝ} {wi wd q : ℝ} (hd : wd ≠ 0) (hq : 0 ≤ q) (hq' : q ≤ 1 / 10^6)
    (he : (failures (DecodedRows B V X) : ℝ) ≤ (M : ℝ)^2 / 100)
    (hs : (failures (SumAccurate B i d) : ℝ) ≤ 11000 * q^2 * (M : ℝ)^2)
    (ht : (failures (StepAccurate B i d wi wd) : ℝ) ≤ 7500 * q^2 * M) :
    wi / wd = (ord V : ℝ) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hq2 : q^2 ≤ (1 / 10^6 : ℝ)^2 := pow_le_pow_left₀ hq hq' 2
  have hqM := mul_le_mul_of_nonneg_right hq2 (sq_nonneg (M : ℝ))
  have htM := mul_le_mul_of_nonneg_right ht hm.le
  apply decoded_integrality (B := B) (V := V) (X := X) (i := i) (d := d) hd
  · have h : 6 * ((failures (DecodedRows B V X) : ℝ) + failures (SumAccurate B i d)) <
        (M : ℝ) * M := by
      linarith only [he, hs, hqM, pow_pos hm 2]
    exact_mod_cast h
  · have h : 4 * ((failures (DecodedRows B V X) : ℝ) + failures (SumAccurate B i d)) +
        ((failures (DecodedRows B V X) : ℝ) + (failures (StepAccurate B i d wi wd) : ℝ) * M) <
        (M : ℝ) * M := by
      linarith only [he, hs, htM, hqM, pow_pos hm 2]
    exact_mod_cast h

end LinearTest.Valuation
