import LinearTest.Nested
import LinearTest.Product

/-!
# True carries from rounded bins

The counting and lifting part of H.2(ii) (= accompanying A.2(ii)).
All probabilities below are represented by unnormalized counts on the
common period. The two scalar functions in a pair use the same reports as
the subsequent product or valuation test.
-/

noncomputable section
namespace LinearTest.Carry
open Finset
open LinearTest.Valuation (Charts Reports sumCarry stepCarry SumAccurate StepAccurate)
open LinearTest.Product (Phase)

variable {M : ℕ}

/-- Nearest integer with arbitrary tie breaking. -/
def Rounded (x : ℝ) (k : ℤ) : Prop := |x - (k : ℝ)| ≤ 1 / 2

/-- The three lift errors and the nearest integer force the true integral carry. -/
theorem exact_round {x y z a b c : ℝ} {k : ℤ} (hx : |x - a| ≤ 1 / 32)
    (hy : |y - b| ≤ 1 / 32) (hz : |z - c| ≤ 1 / 32)
    (h : ((x + y - z : ℝ) : Phase) = 0) (hk : Rounded (a + b - c) k) :
    x + y - z = (k : ℝ) := by
  apply sub_eq_zero.mp
  apply Product.lift_zero
  · rw [abs_lt]
    unfold Rounded at hk
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
    obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
    obtain ⟨hk₁, hk₂⟩ := abs_le.mp hk
    constructor <;> linarith
  · have h' : ((k : ℝ) : Phase) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by rw [zsmul_eq_mul, mul_one]⟩
    rw [AddCircle.coe_sub, h, h', sub_zero]

def Near (s b : ZMod M → ℝ) (n : ZMod M) : Prop := |s n - b n| ≤ 1 / 32

def SumFreq (s : Charts M ℝ) (p : ZMod M × ZMod M) : Prop :=
  (sumCarry s p.1 p.2 : Phase) = 0

def StepFreq (s : Charts M ℝ) (w : ℝ) (n : ZMod M) : Prop :=
  (stepCarry s w n : Phase) = 0

variable [NeZero M]

theorem second_count (P : ZMod M → Prop) :
    failures (fun p : ZMod M × ZMod M => P p.2) = failures P * M := by
  rw [failures_prod]
  simp [sum_const, ZMod.card, mul_comm]

theorem sum_count (P : ZMod M → Prop) :
    failures (fun p : ZMod M × ZMod M => P (p.1 + p.2)) = failures P * M := by
  rw [failures_prod]
  have h (n : ZMod M) : failures (fun m => P (n + m)) = failures P :=
    failures_equiv (Equiv.addLeft n) P
  simp [h, sum_const, ZMod.card, mul_comm]

/-- Single-coordinate sum bound before substituting numerical estimates. -/
theorem sum_bound {s b : Charts M ℝ} {C : ZMod M × ZMod M → ℤ}
    (hr : ∀ p, Rounded (sumCarry b p.1 p.2) (C p)) :
    failures (fun p : ZMod M × ZMod M => sumCarry s p.1 p.2 = (C p : ℝ)) ≤
      failures (SumFreq s) + (failures (Near s.x b.x) * M +
        (failures (Near s.y b.y) * M + failures (Near s.s b.s) * M)) := by
  rw [← Valuation.ignored_summand (Near s.x b.x), ← second_count (Near s.y b.y),
    ← sum_count (Near s.s b.s)]
  let A := fun p : ZMod M × ZMod M => Near s.x b.x p.1
  let B := fun p : ZMod M × ZMod M => Near s.y b.y p.2
  let D := fun p : ZMod M × ZMod M => Near s.s b.s (p.1 + p.2)
  have h := failures_and (SumFreq s) (fun p => A p ∧ B p ∧ D p)
  refine le_trans (failures_mono (P := fun p => SumFreq s p ∧ A p ∧ B p ∧ D p) ?_) ?_
  · intro p hp
    exact exact_round hp.2.1 hp.2.2.1 hp.2.2.2 hp.1 (hr p)
  · exact le_trans h (Nat.add_le_add_left
      (le_trans (failures_and A _) (Nat.add_le_add_left (failures_and B D) _)) _)

/-- Single-coordinate step bound. The scalar estimate holds at every root. -/
theorem step_bound {s b : Charts M ℝ} {w a : ℝ} {C : ZMod M → ℤ}
    (hwa : |w - a| ≤ 1 / 32) (hr : ∀ n, Rounded (stepCarry b a n) (C n)) :
    failures (fun n => stepCarry s w n = (C n : ℝ)) ≤
      failures (StepFreq s w) + (failures (Near s.x b.x) + failures (Near s.x b.x)) := by
  let P := Near s.x b.x
  let R := fun n => P (n + 1)
  have he : failures R = failures P := failures_equiv (Equiv.addRight 1) P
  refine le_trans (failures_mono (P := fun n => StepFreq s w n ∧ P n ∧ R n) ?_) ?_
  · intro n hn
    exact exact_round hn.2.1 hwa hn.2.2 hn.1 (hr n)
  · have hf := failures_and P R
    rw [he] at hf
    exact le_trans (failures_and _ _) (Nat.add_le_add_left hf _)

/-- The separate bounds used in the H.2 union estimate on one coordinate. -/
structure Estimates (q w a : ℝ) (s b : Charts M ℝ) : Prop where
  x : (failures (Near s.x b.x) : ℝ) ≤ 1600 * q^2 * M
  y : (failures (Near s.y b.y) : ℝ) ≤ 1600 * q^2 * M
  z : (failures (Near s.s b.s) : ℝ) ≤ 1600 * q^2 * M
  scalar : |w - a| ≤ 5 * q / 4
  sum : (failures (SumFreq s) : ℝ) ≤ 200 * q^2 * (M : ℝ)^2
  step : (failures (StepFreq s w) : ℝ) ≤ 200 * q^2 * M

theorem Estimates.sum_count_bound {q w a : ℝ} {s b : Charts M ℝ} {C : ZMod M × ZMod M → ℤ}
    (h : Estimates q w a s b) (hr : ∀ p, Rounded (sumCarry b p.1 p.2) (C p)) :
    (failures (fun p : ZMod M × ZMod M => sumCarry s p.1 p.2 = (C p : ℝ)) : ℝ) ≤
      5000 * q^2 * (M : ℝ)^2 := by
  have hb := Nat.cast_le (α := ℝ) |>.mpr (sum_bound (s := s) hr)
  push_cast at hb
  have hm := Nat.cast_nonneg (α := ℝ) M
  linarith only [hb, h.sum, mul_le_mul_of_nonneg_right h.x hm,
    mul_le_mul_of_nonneg_right h.y hm, mul_le_mul_of_nonneg_right h.z hm]

theorem Estimates.step_count_bound {q w a : ℝ} {s b : Charts M ℝ} {C : ZMod M → ℤ}
    (h : Estimates q w a s b) (hq : q ≤ 1 / 10^6)
    (hr : ∀ n, Rounded (stepCarry b a n) (C n)) :
    (failures (fun n => stepCarry s w n = (C n : ℝ)) : ℝ) ≤ 3400 * q^2 * M := by
  have hwa : |w - a| ≤ 1 / 32 := by linarith only [h.scalar, hq]
  have hb := Nat.cast_le (α := ℝ) |>.mpr (step_bound (s := s) hwa hr)
  push_cast at hb
  linarith only [hb, h.step, h.x]

/-- The four nearest-integer instructions at the two coordinates. -/
structure Rounding (B : Reports M) (b b' : Charts M ℝ) (a a' : ℝ) : Prop where
  sumLeft : ∀ p, Rounded (sumCarry b p.1 p.2) (B.sum p).1
  sumRight : ∀ p, Rounded (sumCarry b' p.1 p.2) (B.sum p).2
  stepLeft : ∀ n, Rounded (stepCarry b a n) (B.step n).1
  stepRight : ∀ n, Rounded (stepCarry b' a' n) (B.step n).2

private theorem real_union {G : Type*} [Fintype G] {P Q R : G → Prop} {x y : ℝ}
    (h : ∀ z, P z ∧ Q z → R z) (hp : (failures P : ℝ) ≤ x) (hq : (failures Q : ℝ) ≤ y) :
    (failures R : ℝ) ≤ x + y := by
  have hb := Nat.cast_le (α := ℝ) |>.mpr (le_trans (failures_mono h) (failures_and P Q))
  rw [Nat.cast_add] at hb
  exact le_trans hb (add_le_add hp hq)

/-- H.2 carry estimates for any two coordinates, including i and d in C.2.
No product gate involving that pair is required for these bounds. -/
theorem pair_bounds {q w w' a a' : ℝ} {s s' b b' : Charts M ℝ} {B : Reports M}
    (h : Estimates q w a s b) (h' : Estimates q w' a' s' b') (hq : q ≤ 1 / 10^6)
    (hr : Rounding B b b' a a') :
    (failures (SumAccurate B s s') : ℝ) ≤ 10000 * q^2 * (M : ℝ)^2 ∧
    (failures (StepAccurate B s s' w w') : ℝ) ≤ 6800 * q^2 * M := by
  constructor
  · refine le_trans (real_union (fun _ ha => ha)
      (h.sum_count_bound (C := fun p => (B.sum p).1) hr.sumLeft)
      (h'.sum_count_bound (C := fun p => (B.sum p).2) hr.sumRight)) ?_
    linarith
  · refine le_trans (real_union (fun _ ha => ha)
      (h.step_count_bound (C := fun n => (B.step n).1) hq hr.stepLeft)
      (h'.step_count_bound (C := fun n => (B.step n).2) hq hr.stepRight)) ?_
    linarith

/-- The fitted Q sum and step identities using the *reported* carries. -/
def FittedSum (B : Reports M) (wh wj : ℝ) (Q : Charts M Phase) (p : ZMod M × ZMod M) : Prop :=
  Q.s (p.1 + p.2) - Q.x p.1 - Q.y p.2 =
    ((-((B.sum p).1 : ℝ) * wh + ((B.sum p).2 : ℝ) * wj : ℝ) : Phase)

def FittedStep (B : Reports M) (wh wj : ℝ) (Q : Charts M Phase) (n : ZMod M) : Prop :=
  Q.x (n + 1) - Q.x n =
    ((-((B.step n).1 : ℝ) * wh + ((B.step n).2 : ℝ) * wj : ℝ) : Phase)

/-- H.2(ii), from the individual comparison and lift estimates to the joint
true-carry bounds. A rejected Q frequency comparison costs at most 200 q². -/
theorem true_carry_bounds {q wh wj w0 wi a0 ai : ℝ} {s0 si b0 bi : Charts M ℝ}
    {B : Reports M} {Q : Charts M Phase} (h0 : Estimates q w0 a0 s0 b0)
    (hi : Estimates q wi ai si bi) (hq : q ≤ 1 / 10^6) (hr : Rounding B b0 bi a0 ai)
    (hs : (failures (FittedSum B wh wj Q) : ℝ) ≤ 200 * q^2 * (M : ℝ)^2)
    (ht : (failures (FittedStep B wh wj Q) : ℝ) ≤ 200 * q^2 * M) :
    (failures (Product.SumRow wh wj Q s0 si) : ℝ) ≤ 11000 * q^2 * (M : ℝ)^2 ∧
    (failures (Product.StepRow wh wj w0 wi Q s0 si) : ℝ) ≤ 7500 * q^2 * M := by
  obtain ⟨h₁, h₂⟩ := pair_bounds h0 hi hq hr
  constructor
  · refine le_trans (real_union ?_ h₁ hs) ?_
    · intro p hp
      exact ⟨(B.sum p).1, (B.sum p).2, hp.1.1, hp.1.2, hp.2⟩
    · linarith only [mul_nonneg (sq_nonneg q) (sq_nonneg (M : ℝ))]
  · refine le_trans (real_union ?_ h₂ ht) ?_
    · intro n hn
      exact ⟨(B.step n).1, (B.step n).2, hn.1.1, hn.1.2, hn.2⟩
    · linarith only [mul_nonneg (sq_nonneg q) (Nat.cast_nonneg (α := ℝ) M)]

/-- A product is forced directly from the separate frequency and lift
estimates and the corrected mean, before substituting the true carries. -/
theorem product_of_reports {q wh wj w0 wi a0 ai : ℝ} {s0 si b0 bi : Charts M ℝ}
    {B : Reports M} {Q : Charts M Phase} (h0 : Estimates q w0 a0 s0 b0)
    (hi : Estimates q wi ai si bi) (hq : 0 ≤ q) (hq' : q ≤ 1 / 10^6)
    (hr : Rounding B b0 bi a0 ai)
    (hs : (failures (FittedSum B wh wj Q) : ℝ) ≤ 200 * q^2 * (M : ℝ)^2)
    (ht : (failures (FittedStep B wh wj Q) : ℝ) ≤ 200 * q^2 * M)
    (hh : |wh| < 1 / 200) (hj : |wj| < 1 / 200)
    (hw : |w0| < 1 / 200) (hw' : |wi| < 1 / 200)
    (hmean : 4 / 5 * (M : ℝ) <
      ‖∑ n, Product.e (Product.corrected wh wj Q.x s0.x si.x n)‖) :
    wh * w0 = wi * wj := by
  obtain ⟨h₁, h₂⟩ := true_carry_bounds h0 hi hq' hr hs ht
  exact Product.product_identity hh hj hw hw' hq hq' hmean h₁ h₂

/-- The same two-coordinate bounds feed the nested valuation test. -/
theorem integrality_of_reports {q wi wd ai ad : ℝ} {si sd bi bd : Charts M ℝ}
    {B : Reports M} {V : ℚˣ} {X : Charts M ℚˣ} (hi : Estimates q wi ai si bi)
    (hd : Estimates q wd ad sd bd) (hq : 0 ≤ q) (hq' : q ≤ 1 / 10^6)
    (hr : Rounding B bi bd ai ad) (hwd : wd ≠ 0)
    (he : (failures (Valuation.DecodedRows B V X) : ℝ) ≤ (M : ℝ)^2 / 100) :
    wi / wd = (padicValRat 2 (V : ℚ) : ℝ) := by
  obtain ⟨h₁, h₂⟩ := pair_bounds hi hd hq' hr
  apply Valuation.decoded_integrality_quantitative (i := si) (d := sd) hwd hq hq' he
  · linarith only [h₁, mul_nonneg (sq_nonneg q) (sq_nonneg (M : ℝ))]
  · linarith only [h₂, mul_nonneg (sq_nonneg q) (Nat.cast_nonneg (α := ℝ) M)]

end LinearTest.Carry
