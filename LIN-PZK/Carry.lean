import LinearTest.SumTest
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lemma 3.4. Recovery from the two carry tests

The stored digits may be arbitrary real numbers. The addition test is
sampled with the second input from a given query law and the first input
uniform and independent. This covers nonuniform symbol digits, including
laws concentrated at one address. All bounds are independent of L.
-/

noncomputable section
namespace PZK.Carry
open LinearTest Finset
open scoped Classical BigOperators

def miss (P : Prop) : ℝ := if P then 0 else 1

theorem miss_nonneg (P : Prop) : 0 ≤ miss P := by unfold miss; split <;> norm_num

theorem miss_lt {P : Prop} (h : miss P < 1) : P := by
  by_contra h'
  simp [miss, h'] at h

private theorem three {P Q R S : Prop} (h : P → Q → R → S) :
    miss S ≤ miss P + miss Q + miss R := by
  by_cases hs : S
  · rw [miss, if_pos hs]
    exact add_nonneg (add_nonneg (miss_nonneg _) (miss_nonneg _)) (miss_nonneg _)
  rw [miss, if_neg hs]
  by_cases hp : P
  · by_cases hq : Q
    · simp [miss, hp, hq, show ¬R from fun hr => hs (h hp hq hr)]
    · have he : miss Q = 1 := if_neg hq
      linarith [miss_nonneg P, miss_nonneg R]
  · have he : miss P = 1 := if_neg hp
    linarith [miss_nonneg Q, miss_nonneg R]

variable {Ω : Type*} [Fintype Ω]

private theorem count_error (P : Ω → Prop) :
    (𝔼 x, miss (P x)) = (failures P : ℝ) / Fintype.card Ω := by
  rw [Fintype.expect_eq_sum_div_card, failures, ← Finset.sum_boole]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [miss, h]

variable {L : ℕ} [NeZero L]
variable (z : ZMod L → ℝ) (d D : ℝ)

/-- The floor of (a+c)/L in the ordinary integer representatives. -/
def carry (a c : ZMod L) : ℕ := (a.val + c.val) / L

/-- Equation (27) with a freely chosen second marginal. -/
def addError (z : ZMod L → ℝ) (D : ℝ) (c : Ω → ZMod L) : ℝ :=
  𝔼 w, 𝔼 a : ZMod L, miss (z a + z (c w) = z (a + c w) + carry a (c w) * D)

/-- Equation (28), using the integer 1 for the carry. -/
def incError (z : ZMod L → ℝ) (d D : ℝ) : ℝ :=
  𝔼 a : ZMod L, miss (z a + d = z (a + 1) + ((a.val + 1) / L : ℕ) * D)

def digitError (z : ZMod L → ℝ) (d : ℝ) (c : Ω → ZMod L) : ℝ :=
  𝔼 w, miss (z (c w) = d * (c w).val)

def offset (z : ZMod L → ℝ) (D : ℝ) (a : ZMod L) : ℝ := z a - a.val * (D / L)

private theorem carry_balance (a : ZMod L) (j : ℕ) :
    (a.val : ℝ) * (D / L) + j * (D / L) =
      (a + (j : ZMod L)).val * (D / L) + ((a.val + j) / L : ℕ) * D := by
  have hc : (a + (j : ZMod L)).val + L * ((a.val+j)/L) = a.val + j := by
    have he : a + (j : ZMod L) = ((a.val + j : ℕ) : ZMod L) := by simp
    rw [he, ZMod.val_natCast]
    exact Nat.mod_add_div _ _
  have hh : ((a + (j : ZMod L)).val : ℝ) + L * (((a.val+j)/L : ℕ):ℝ) = a.val + (j : ℝ) := by
    exact_mod_cast hc
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  rw [← add_mul, ← hh, add_mul, mul_comm (L:ℝ), mul_assoc, mul_div_cancel₀ _ hn]

theorem addition_iff (a c : ZMod L) :
    z a + z c = z (a+c) + carry a c * D ↔
    offset z D a + offset z D c = offset z D (a+c) := by
  have hh := carry_balance D a c.val
  rw [ZMod.natCast_zmod_val] at hh
  unfold carry offset
  constructor <;> intro h <;> linarith only [h, hh]

theorem increment_iff (a : ZMod L) :
    z a + d = z (a + 1) + ((a.val + 1) / L : ℕ) * D ↔
    offset z D a + (d - D/L) = offset z D (a+1) := by
  have hh := carry_balance D a 1
  rw [Nat.cast_one, Nat.cast_one, one_mul] at hh
  unfold offset
  constructor <;> intro h <;> linarith only [h, hh]

/-- Any additive map into the reals from a cyclic group of finite order
vanishes. This is why the affine conclusion of sum stability suffices. -/
private theorem hom_zero (H : ZMod L →+ ℝ) (x : ZMod L) : H x = 0 := by
  have he := map_nsmul H L x
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast (NeZero.ne L))

private theorem frequent {ε : ℝ} (hs : 7 * ε < 1) (hu : addError z D id ≤ ε) :
    ∃ t : ℝ, (𝔼 a, miss (offset z D a = t)) ≤ 2 * ε := by
  let b := offset z D
  let P (p : ZMod L × ZMod L) := b p.1 + b p.2 = b (p.1 + p.2)
  have he : (𝔼 p, miss (P p)) = addError z D id := by
    rw [← univ_product_univ, expect_product, expect_comm]
    simp only [addError, id, addition_iff]
    rfl
  have hn : 0 < (Fintype.card (ZMod L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : (failures P : ℝ) ≤ ε * (Fintype.card (ZMod L) : ℝ)^2 := by
    rw [count_error, Fintype.card_prod, Nat.cast_mul, ← sq] at he
    exact (div_le_iff₀ (pow_pos hn 2)).mp (he.trans_le hu)
  obtain ⟨H,t,h⟩ := sum_stability_fraction b b b hb (by linarith)
  simp only [hom_zero, add_zero] at h
  refine ⟨t,?_⟩
  rw [count_error]
  exact (div_le_iff₀ hn).mpr h

/-- Test a fixed increment against the same frequent value at both endpoints.
The increment need not be sampled uniformly. -/
private theorem increment_bound (b : ZMod L → ℝ) (t u : ℝ) (c : ZMod L) :
    miss (u = 0) ≤ (𝔼 a, miss (b a + u = b (a+c))) + 2 * (𝔼 a, miss (b a = t)) := by
  have hh (a : ZMod L) : miss (u = 0) ≤ miss (b a + u = b (a + c)) +
      miss (b a = t) + miss (b (a+c) = t) :=
    three (fun h₁ h₂ h₃ => by linarith)
  have he := expect_le_expect (s := univ) (fun a _ => hh a)
  have hshift : (𝔼 a, miss (b (a+c) = t)) = 𝔼 a, miss (b a = t) :=
    Fintype.expect_equiv (Equiv.addRight c) _ _ (fun _ => rfl)
  rw [Fintype.expect_const, expect_add_distrib, expect_add_distrib, hshift, add_assoc,
      ← two_mul] at he
  exact he

variable [Nonempty Ω]

private theorem marginal_bound (c : Ω → ZMod L) {ε t : ℝ}
    (ht : (𝔼 a, miss (offset z D a = t)) ≤ 2 * ε) :
    (𝔼 w, miss (offset z D (c w) = 0)) ≤ addError z D c + 4 * ε := by
  have h := expect_le_expect (s := univ) fun w _ =>
    increment_bound (offset z D) t (offset z D (c w)) (c w)
  rw [expect_add_distrib, Fintype.expect_const] at h
  unfold addError
  simp_rw [addition_iff]
  exact h.trans (add_le_add le_rfl (by linarith))

/-- Quantitative Lemma 3.4. The same two tests of the uniform law determine
the radix. Each additional law has an error bound using only its own
addition test and the uniform test, regardless of concentration. -/
theorem recovery (c : Ω → ZMod L) {ε : ℝ} (hs : 7*ε < 1)
    (hu : addError z D id ≤ ε) (hi : incError z d D ≤ ε) :
    D = L * d ∧ digitError z d id ≤ 2 * ε ∧
      digitError z d c ≤ addError z D c + 4 * ε := by
  obtain ⟨t,ht⟩ := frequent z D hs hu
  have hi' := increment_bound (offset z D) t (d - D/L) 1
  unfold incError at hi
  simp_rw [increment_iff] at hi
  have hd : d = D/L := sub_eq_zero.mp (miss_lt (by linarith only [hi', ht, hi, hs]))
  have hzero : t = 0 := by
    have h₀ := marginal_bound z D id ht
    have h₁ (a : ZMod L) : miss (t = 0) ≤
        miss (offset z D a = t) + miss (offset z D a = 0) := by
      have h := three (P := offset z D a = t) (Q := offset z D a = 0) (R := True)
        (S := t = 0) (fun e₁ e₂ _ => e₁.symm.trans e₂)
      simpa [miss] using h
    have h₂ := expect_le_expect (s := univ) (fun a _ => h₁ a)
    rw [Fintype.expect_const, expect_add_distrib] at h₂
    simp only [id] at h₀
    exact miss_lt (by linarith)
  have hD : D = L * d := by
    have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
    rw [hd, mul_div_cancel₀ _ hn]
  have good (a : ZMod L) : z a = d * a.val ↔ offset z D a = 0 := by
    rw [hd, offset, sub_eq_zero, mul_comm]
  refine ⟨hD, ?_, ?_⟩
  · unfold digitError
    simp_rw [good]
    exact hzero ▸ ht
  · unfold digitError
    simp_rw [good]
    exact marginal_bound z D c ht

end PZK.Carry
