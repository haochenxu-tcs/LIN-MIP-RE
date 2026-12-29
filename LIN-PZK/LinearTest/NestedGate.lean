import LinearTest.Nested
import LinearTest.Registers
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases

/-!
# Active valuation branches in P C.2 and E 4.2

A single list of elementary gates checks both reported carries at an outer
root. The chosen operands vary with the reports. The gate count and all
ports of the shared quantities are fixed. Compiling the list inserts the
physical header and the additional product wires needed for scaling.
-/

noncomputable section
namespace LinearTest.NestedGate
open Registers
open Valuation (Charts Reports DecodedRows)

abbrev Pair (M : ℕ) := ZMod M × ZMod M

def InRange (c : ℤ × ℤ) : Prop :=
  -2 ≤ c.1 ∧ c.1 ≤ 2 ∧ -2 ≤ c.2 ∧ c.2 ≤ 2

inductive Slot where
  | id | two | half | four | quarter
  | v | vi | vsq | visq
  | x | y | s | w | xi | yi | si | wi
  | xy | sum | step
  deriving DecidableEq, Fintype

/-- The only branch-dependent instruction is selection of an operand. -/
def pick (a b aa bb : Slot) (k : ℤ) : Slot :=
  if k = 2 then aa else if k = 1 then a else if k = 0 then .id else
    if k = -1 then b else bb

def factor (c : ℤ × ℤ) := pick .two .half .four .quarter (-c.1)
def power (c : ℤ × ℤ) := pick .v .vi .vsq .visq c.2

/-- x, y, s, w stand for X(n), Y(m), S(n+m), X(n+1).
The intermediate sum and step slots hold the products before the final
power of V. Each final product is required to equal the shared output. -/
def circuit (s t : ℤ × ℤ) : List (Gate Slot) :=
  [.one .id, .add .id .id .two, .mul .two .half .id,
   .mul .two .two .four, .mul .half .half .quarter,
   .mul .v .vi .id, .mul .v .v .vsq, .mul .vi .vi .visq,
   .mul .x .xi .id, .mul .y .yi .id, .mul .s .si .id, .mul .w .wi .id,
   .mul .x .y .xy, .mul .xy (factor s) .sum, .mul .sum (power s) .s,
   .mul .x (factor t) .step, .mul .step (power t) .w]

abbrev N := 17
abbrev Physical := Wire Slot N → ℚ

theorem length_circuit (s t : ℤ × ℤ) : (circuit s t).length = N := rfl

variable {M : ℕ}

def Valid (B : Reports M) (r : Pair M → Physical) (p : Pair M) : Prop :=
  InRange (B.sum p) ∧ InRange (B.step p.1) ∧
  Solves (compile (circuit (B.sum p) (B.step p.1))) (r p)

/-- Equality constraints on the physical registers, before dividing by
the common scale. No nonvanishing is required, even for the scale. -/
structure Shared (r : Pair M → Physical) where
  d : ℚ
  V : ℚ
  X : Charts M ℚ
  scale : ∀ p, r p .scale = d
  v : ∀ p, r p (.old .v) = V
  x : ∀ p, r p (.old .x) = X.x p.1
  y : ∀ p, r p (.old .y) = X.y p.2
  s : ∀ p, r p (.old .s) = X.s (p.1 + p.2)
  w : ∀ p, r p (.old .w) = X.x (p.1 + 1)

/-- Values at unused zero entries can be replaced by one. -/
def repair (x : ℚ) : ℚˣ := if h : x = 0 then 1 else Units.mk0 x h

theorem val_repair {x : ℚ} (hx : x ≠ 0) : (repair x : ℚ) = x := by
  simp [repair, hx]

def recover (d : ℚ) (X : Charts M ℚ) : Charts M ℚˣ :=
  ⟨fun n => repair (X.x n / d), fun n => repair (X.y n / d), fun n => repair (X.s n / d)⟩

theorem pick_eq {f : Slot → ℚ} {a b aa bb : Slot} {k : ℤ} (hk : -2 ≤ k) (hk' : k ≤ 2)
    (h : f .id = 1) (hab : f a * f b = f .id)
    (ha : f a * f a = f aa) (hb : f b * f b = f bb) :
    f (pick a b aa bb k) = f a ^ k := by
  have hi := eq_inv_of_mul_eq_one_right (hab.trans h)
  interval_cases k <;> norm_num [pick, ← ha, ← hb, h, hi] <;>
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] <;> simp [pow_two]

theorem operands {f : Slot → ℚ} {c : ℤ × ℤ} (hc : InRange c)
    (h : f .id = 1) (ht : f .id + f .id = f .two)
    (hu : f .two * f .half = f .id) (hf : f .two * f .two = f .four)
    (hq : f .half * f .half = f .quarter)
    (hv : f .v * f .vi = f .id) (ha : f .v * f .v = f .vsq)
    (hb : f .vi * f .vi = f .visq) :
    f (factor c) = (2 : ℚ) ^ (-c.1) ∧ f (power c) = f .v ^ c.2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have ht' : f .two = 2 := by linarith
  exact ⟨(pick_eq (k := -c.1) (by omega) (by omega) h hu hf hq).trans
    (by rw [ht']), pick_eq h₃ h₄ h hv ha hb⟩

theorem raw_sound {s t : ℤ × ℤ} {f : Slot → ℚ} (hs : InRange s) (ht : InRange t)
    (h : Solves (circuit s t) f) :
    repair (f .s) = repair (f .x) * repair (f .y) * Valuation.two ^ (-s.1) *
      repair (f .v) ^ s.2 ∧
    repair (f .w) = repair (f .x) * Valuation.two ^ (-t.1) * repair (f .v) ^ t.2 := by
  simp [Solves, circuit, Holds] at h
  obtain ⟨ho,hd,hu,hf,hq,hv,hv2,hvi2,hx,hy,hz,hw,hxy,hs₁,hs₂,ht₁,ht₂⟩ := h
  obtain ⟨hf₁,hp₁⟩ := operands hs ho hd hu hf hq hv hv2 hvi2
  obtain ⟨hf₂,hp₂⟩ := operands ht ho hd hu hf hq hv hv2 hvi2
  have nn {a b : Slot} (ha : f a * f b = f .id) : (repair (f a) : ℚ) = f a :=
    val_repair (left_ne_zero_of_mul (ne_of_eq_of_ne (ha.trans ho) one_ne_zero))
  have htwo : (Valuation.two : ℚ) = 2 := rfl
  constructor <;> apply Units.ext
  · simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, nn hz, nn hx, nn hy, nn hv, htwo]
    rw [← hf₁, ← hp₁, hxy, hs₁, hs₂]
  · simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, nn hw, nn hx, nn hv, htwo]
    rw [← hf₂, ← hp₂, ht₁, ht₂]

theorem valid_rows {B : Reports M} {r : Pair M → Physical} (h : Shared r)
    {p : Pair M} (hp : Valid B r p) :
    DecodedRows B (repair (h.V / h.d)) (recover h.d h.X) p := by
  obtain ⟨hs, ht, hw⟩ := hp
  have hg := raw_sound hs ht (sound hw).2
  simp only [decode, h.scale, h.v, h.x, h.y, h.s, h.w] at hg
  exact hg

variable [NeZero M]

theorem rows {B : Reports M} {r : Pair M → Physical} (h : Shared r)
    (hb : (failures (Valid B r) : ℝ) ≤ (M : ℝ)^2 / 100) :
    ∃ V : ℚˣ, ∃ X : Charts M ℚˣ, (failures (DecodedRows B V X) : ℝ) ≤ (M : ℝ)^2 / 100 :=
  ⟨_, _, (Nat.cast_le.mpr (failures_mono (fun _ => valid_rows h))).trans hb⟩

section Markov
variable {J Z : Type*} [Fintype J] [Fintype Z] [Nonempty Z]

/-- Conditional failure at most 10⁻²⁰ for each inner test. -/
def Conditional (P : J → Pair M × Z → Prop) (p : Pair M) : Prop :=
  ∀ j, 10^20 * failures (fun z => P j (p,z)) ≤ Fintype.card Z

/-- A union bound on the global failure counts suffices. Tests can be
correlated, and no lower bound on the frequency of a branch is required. -/
theorem few_bad {B : Reports M} {r : Pair M → Physical} {P : J → Pair M × Z → Prop}
    (hsmall : 100 * 10^20 * (∑ j, failures (P j)) ≤ M^2 * Fintype.card Z)
    (hs : ∀ p, Conditional P p → Valid B r p) :
    (failures (Valid B r) : ℝ) ≤ (M : ℝ)^2 / 100 := by
  have h₁ := Nat.mul_le_mul_right (Fintype.card Z) (failures_mono hs)
  have h₂ := Valuation.few_bad_fibers P (10^20)
  have hb : 100 * failures (Valid B r) ≤ M^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Z))
    rw [Nat.mul_assoc] at hsmall ⊢
    exact (Nat.mul_le_mul_left 100 (h₁.trans h₂)).trans hsmall
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100), mul_comm]
  exact_mod_cast hb

theorem rows_markov {B : Reports M} {r : Pair M → Physical} {P : J → Pair M × Z → Prop}
    (h : Shared r)
    (hsmall : 100 * 10^20 * (∑ j, failures (P j)) ≤ M^2 * Fintype.card Z)
    (hs : ∀ p, Conditional P p → Valid B r p) :
    ∃ V : ℚˣ, ∃ X : Charts M ℚˣ, (failures (DecodedRows B V X) : ℝ) ≤ (M : ℝ)^2 / 100 :=
  rows h (few_bad hsmall hs)

end Markov
end LinearTest.NestedGate
