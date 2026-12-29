import LinearTest.SumTest
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The valuation test

Lemma C.1 of the parity manuscript, identical to Lemma 4.1 of the finite-arithmetic
manuscript. A row asserts existence of *integer* exponents whose casts are exactly
the indicated real carries. This formulation also counts a nonintegral carry as
a failure. It does not require any consistency of lifts on rejected rows.
-/

noncomputable section
namespace LinearTest.Valuation

/-- All three charts are indexed by one common period. -/
structure Charts (M : ℕ) (A : Type) where
  x : ZMod M → A
  y : ZMod M → A
  s : ZMod M → A

variable {M : ℕ} [NeZero M]

/-- A real representative of a frequency on the cyclic group. -/
def Frequency (M : ℕ) (w : ℝ) : Prop := ∃ k : ℤ, (M : ℝ) * w = k

/-- A lift at each residue. No choice of a half-open fundamental domain is needed. -/
def IsLift (w : ℝ) (f : ZMod M → ℝ) : Prop :=
  ∀ z, ∃ k : ℤ, f z = (z.val : ℝ) * w + k

def Honest (w : ℝ) (a : Charts M ℝ) : Prop :=
  IsLift w a.x ∧ IsLift w a.y ∧ IsLift w a.s

/-- The valuation is Mathlib's rational 2-adic valuation, only on nonzero inputs. -/
def ord (u : ℚˣ) : ℤ := padicValRat 2 (u : ℚ)

def two : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)

theorem ord_two : ord two = 1 := by
  change padicValRat 2 (2 : ℚ) = 1
  simpa only [Nat.cast_ofNat] using padicValRat.self (p := 2) (by decide)

theorem ord_mul (u v : ℚˣ) : ord (u * v) = ord u + ord v :=
  padicValRat.mul u.ne_zero v.ne_zero

theorem ord_zpow (u : ℚˣ) (k : ℤ) : ord (u ^ k) = k * ord u := by
  unfold ord
  rw [Units.val_zpow_eq_zpow_val]
  cases k with
  | ofNat n =>
    change padicValRat 2 ((u : ℚ) ^ (n : ℤ)) = (n : ℤ) * _
    rw [zpow_natCast, padicValRat.pow u.ne_zero]
  | negSucc n =>
    rw [zpow_negSucc, padicValRat.inv, padicValRat.pow u.ne_zero, Int.negSucc_eq]
    push_cast
    ring

/-- Multiply input u by the carry correction to obtain output v. -/
def Row (V u v : ℚˣ) (ci cd : ℝ) : Prop :=
  ∃ i d : ℤ, ci = (i : ℝ) ∧ cd = (d : ℝ) ∧ v = u * two ^ (-i) * V ^ d

def sumCarry (a : Charts M ℝ) (n m : ZMod M) : ℝ :=
  a.x n + a.y m - a.s (n + m)

def stepCarry (a : Charts M ℝ) (w : ℝ) (n : ZMod M) : ℝ :=
  a.x n + w - a.x (n + 1)

/-- Equation (C.1) on one sum. -/
def SumRow (i d : Charts M ℝ) (V : ℚˣ) (X : Charts M ℚˣ) (p : ZMod M × ZMod M) : Prop :=
  Row V (X.x p.1 * X.y p.2) (X.s (p.1 + p.2))
    (sumCarry i p.1 p.2) (sumCarry d p.1 p.2)

/-- Equation (C.2) on one step. -/
def StepRow (wi wd : ℝ) (i d : Charts M ℝ) (V : ℚˣ) (X : Charts M ℚˣ) (n : ZMod M) : Prop :=
  Row V (X.x n) (X.x (n + 1)) (stepCarry i wi n) (stepCarry d wd n)

section Completeness

omit [NeZero M] in
/-- The period condition allows arbitrary representatives of each input residue. -/
theorem IsLift.atNat {w : ℝ} {f : ZMod M → ℝ} (h : IsLift w f)
    (hw : Frequency M w) (n : ℕ) : ∃ k : ℤ, f n = (n : ℝ) * w + k := by
  obtain ⟨l, hl⟩ := hw
  obtain ⟨k, hk⟩ := h (n : ZMod M)
  rw [ZMod.val_natCast] at hk
  refine ⟨k - (n / M : ℕ) * l, ?_⟩
  rw [hk]
  have hm : ((n % M : ℕ) : ℝ) + (M : ℝ) * ((n / M : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mod_add_div n M
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [← hl, ← hm]
  ring

theorem integral_sumCarry {w : ℝ} {a : Charts M ℝ} (hw : Frequency M w)
    (h : Honest w a) (n m : ZMod M) : ∃ k : ℤ, sumCarry a n m = k := by
  obtain ⟨x, hx⟩ := h.1 n
  obtain ⟨y, hy⟩ := h.2.1 m
  obtain ⟨s, hs⟩ := h.2.2.atNat hw (n.val + m.val)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_add] at hs
  refine ⟨x + y - s, ?_⟩
  rw [sumCarry, hx, hy, hs]
  push_cast
  ring

theorem integral_stepCarry {w : ℝ} {a : Charts M ℝ} (hw : Frequency M w)
    (h : Honest w a) (n : ZMod M) : ∃ k : ℤ, stepCarry a w n = k := by
  obtain ⟨x, hx⟩ := h.1 n
  obtain ⟨y, hy⟩ := h.1.atNat hw (n.val + 1)
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one] at hy
  refine ⟨x - y, ?_⟩
  rw [stepCarry, hx, hy]
  push_cast
  ring

omit [NeZero M] in
/-- The linear terms cancel even if the lifts use different integer offsets. -/
theorem integral_exponent {wi wd : ℝ} {f g : ZMod M → ℝ} {r : ℤ}
    (hf : IsLift wi f) (hg : IsLift wd g) (hr : wi = (r : ℝ) * wd) (n : ZMod M) :
    ∃ k : ℤ, (k : ℝ) = f n - (r : ℝ) * g n := by
  obtain ⟨x, hx⟩ := hf n
  obtain ⟨y, hy⟩ := hg n
  refine ⟨x - r * y, ?_⟩
  rw [hx, hy, hr]
  push_cast
  ring

theorem row_of_exponents {r a b : ℤ} {ci cd : ℝ}
    (hi : ∃ k : ℤ, ci = (k : ℝ)) (hd : ∃ k : ℤ, cd = (k : ℝ))
    (h : (b : ℝ) = (a : ℝ) - ci + (r : ℝ) * cd) :
    Row (two ^ r) (two ^ a) (two ^ b) ci cd := by
  obtain ⟨i, rfl⟩ := hi
  obtain ⟨d, rfl⟩ := hd
  refine ⟨i, d, rfl, rfl, ?_⟩
  rw [← zpow_mul, ← zpow_add, ← zpow_add]
  have he : b = a - i + r * d := by exact_mod_cast h
  rw [he, sub_eq_add_neg]

/-- C.1, honest direction, with explicitly prescribed V = 2^r. -/
theorem completeness {wi wd : ℝ} {i d : Charts M ℝ} {r : ℤ}
    (hwi : Frequency M wi) (hwd : Frequency M wd) (hd : wd ≠ 0)
    (hi : Honest wi i) (hj : Honest wd d) (hr : wi / wd = (r : ℝ)) :
    ∃ X : Charts M ℚˣ, (∀ p, SumRow i d (two ^ r) X p) ∧
      (∀ n, StepRow wi wd i d (two ^ r) X n) := by
  have he := (div_eq_iff hd).mp hr
  choose x hx using integral_exponent hi.1 hj.1 he
  choose y hy using integral_exponent hi.2.1 hj.2.1 he
  choose s hs using integral_exponent hi.2.2 hj.2.2 he
  refine ⟨⟨fun n => two ^ x n, fun n => two ^ y n, fun n => two ^ s n⟩, ?_, ?_⟩
  · rintro ⟨n, m⟩
    change Row (two ^ r) (two ^ x n * two ^ y m) (two ^ s (n + m))
      (sumCarry i n m) (sumCarry d n m)
    rw [← zpow_add]
    apply row_of_exponents (integral_sumCarry hwi hi n m) (integral_sumCarry hwd hj n m)
    rw [Int.cast_add, hs, hx, hy, sumCarry, sumCarry]
    ring
  · intro n
    change Row (two ^ r) (two ^ x n) (two ^ x (n + 1)) (stepCarry i wi n) (stepCarry d wd n)
    apply row_of_exponents (integral_stepCarry hwi hi n) (integral_stepCarry hwd hj n)
    rw [hx, hx, stepCarry, stepCarry, he]
    ring

end Completeness

section Soundness

theorem Row.valuation {V u v : ℚˣ} {ci cd : ℝ} (h : Row V u v ci cd) :
    (ord v : ℝ) = (ord u : ℝ) - ci + (ord V : ℝ) * cd := by
  obtain ⟨i, d, rfl, rfl, rfl⟩ := h
  rw [ord_mul, ord_mul, ord_zpow, ord_zpow, ord_two]
  push_cast
  ring

/-- The corrected chart D. -/
def corrected (V : ℚˣ) (X : ZMod M → ℚˣ) (i d : ZMod M → ℝ) (n : ZMod M) : ℝ :=
  (ord (X n) : ℝ) - i n + (ord V : ℝ) * d n

omit [NeZero M] in
theorem SumRow.additive {i d : Charts M ℝ} {V : ℚˣ} {X : Charts M ℚˣ}
    {p : ZMod M × ZMod M} (h : SumRow i d V X p) :
    corrected V X.x i.x d.x p.1 + corrected V X.y i.y d.y p.2 =
    corrected V X.s i.s d.s (p.1 + p.2) := by
  have he := Row.valuation h
  rw [ord_mul, Int.cast_add, sumCarry, sumCarry] at he
  unfold corrected
  rw [he]
  ring

omit [NeZero M] in
theorem StepRow.increment {wi wd : ℝ} {i d : Charts M ℝ} {V : ℚˣ} {X : Charts M ℚˣ}
    {n : ZMod M} (h : StepRow wi wd i d V X n) :
    corrected V X.x i.x d.x (n + 1) - corrected V X.x i.x d.x n =
    -wi + (ord V : ℝ) * wd := by
  have he := Row.valuation h
  rw [stepCarry, stepCarry] at he
  unfold corrected
  rw [he]
  ring

theorem real_hom_zero (H : ZMod M →+ ℝ) (x : ZMod M) : H x = 0 := by
  have h : M • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have he := congrArg H h
  rw [map_nsmul, nsmul_eq_mul, map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne M))

/-- An accepted step whose endpoints have equal first-chart values.
The predicates S and T can count extra rejected inputs. -/
theorem constant_from_step (s : ZMod M) (a b c : ZMod M → ℝ)
    (S : ZMod M × ZMod M → Prop) (T : ZMod M → Prop)
    (h : ∀ p, S p → a p.1 + b p.2 = c (p.1 + p.2))
    (hs : 6 * failures S < M * M)
    (ht : 4 * failures S + failures T * M < M * M) :
    ∃ n, T n ∧ a (n + s) = a n := by
  let A := fun p : ZMod M × ZMod M => a p.1 + b p.2 = c (p.1 + p.2)
  have hA : failures A ≤ failures S := failures_mono h
  have hb : 6 * failures A < Fintype.card (ZMod M) * Fintype.card (ZMod M) := by
    rw [ZMod.card]
    omega
  obtain ⟨H, z, hH⟩ := sum_stability a b c hb
  simp only [real_hom_zero H, add_zero, ZMod.card] at hH
  let P := fun n => a n = z
  change failures P * M ≤ 2 * failures A at hH
  have hg : failures P + failures (fun n => P (n + s)) + failures T <
      Fintype.card (ZMod M) := by
    rw [show failures (fun n => P (n + s)) = failures P from
      failures_equiv (Equiv.addRight s) P, ZMod.card]
    apply Nat.lt_of_mul_lt_mul_right (a := M)
    rw [Nat.add_mul, Nat.add_mul]
    omega
  obtain ⟨n, h₁, h₂, hn⟩ := exists_good_three hg
  exact ⟨n, hn, Eq.trans h₂ (Eq.symm h₁)⟩

/-- C.1, converse, with the two strict thresholds cleared of denominators.
No frequency or lift restrictions are needed here, since the rows explicitly
include the true carry conditions. -/
theorem soundness_counts {wi wd : ℝ} {i d : Charts M ℝ} {V : ℚˣ} {X : Charts M ℚˣ}
    (hd : wd ≠ 0)
    (hs : 6 * failures (SumRow i d V X) < M * M)
    (ht : 4 * failures (SumRow i d V X) + failures (StepRow wi wd i d V X) * M < M * M) :
    wi / wd = (ord V : ℝ) := by
  obtain ⟨n, hn, he⟩ := constant_from_step 1
    (corrected V X.x i.x d.x) (corrected V X.y i.y d.y) (corrected V X.s i.s d.s)
    (SumRow i d V X) (StepRow wi wd i d V X) (fun _ h => SumRow.additive h) hs ht
  have he' := StepRow.increment hn
  rw [he, sub_self] at he'
  exact (div_eq_iff hd).mpr (by linarith)

/-- C.1, converse with arbitrary real upper bounds on the failure fractions.
There are M² equally probable sums and M equally probable steps. -/
theorem soundness {wi wd : ℝ} {i d : Charts M ℝ} {V : ℚˣ} {X : Charts M ℚˣ}
    {δsum δstep : ℝ} (hd : wd ≠ 0)
    (h₁ : (failures (SumRow i d V X) : ℝ) ≤ δsum * (M : ℝ) ^ 2)
    (h₂ : (failures (StepRow wi wd i d V X) : ℝ) ≤ δstep * M)
    (hs : 6 * δsum < 1) (ht : 4 * δsum + δstep < 1) :
    wi / wd = (padicValRat 2 (V : ℚ) : ℝ) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  apply soundness_counts (i := i) (d := d) (V := V) (X := X) hd
  · have h : 6 * (failures (SumRow i d V X) : ℝ) < (M : ℝ) * M := by
      linarith only [h₁, mul_lt_mul_of_pos_right hs (pow_pos hm 2)]
    exact_mod_cast h
  · have h : 4 * (failures (SumRow i d V X) : ℝ) +
        (failures (StepRow wi wd i d V X) : ℝ) * M < (M : ℝ) * M := by
      linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hm.le,
        mul_lt_mul_of_pos_right ht (pow_pos hm 2)]
    exact_mod_cast h

end Soundness
end LinearTest.Valuation
