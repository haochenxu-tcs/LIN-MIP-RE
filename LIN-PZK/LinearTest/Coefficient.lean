import LinearTest.Valuation
import Mathlib.Tactic.FieldSimp

/-!
# Decoded coefficient tests (primary F.1, accompanying 8.1)

This file starts at the three congruences and the frequency range bound in
the soundness proof, after its Fourier estimates. It proves the implication
to the exact real coefficient identity for *all* external period sizes.
The twist is represented in the principal interval, so the real errors on
good rows have magnitude strictly below one even without selecting a
wrapped pair in advance.
-/

noncomputable section
namespace LinearTest.Coefficient

open Finset

variable {L : ℕ} [NeZero L]

/-- The wrap carry of two representatives in [0,L). -/
def carry (x y : ZMod L) : ℝ := if L ≤ x.val + y.val then 1 else 0

theorem carry_identity (x y : ZMod L) :
    ((x + y).val : ℝ) + L * carry x y = (x.val : ℝ) + y.val := by
  unfold carry
  split
  · rename_i h
    rw [mul_one]
    exact_mod_cast (ZMod.val_add_val_of_le h).symm
  · rename_i h
    rw [mul_zero, add_zero]
    exact_mod_cast ZMod.val_add_of_lt (lt_of_not_ge h)

/-- A real discrepancy vanishes modulo one. -/
def Integral (t : ℝ) : Prop := ∃ k : ℤ, t = k

/-- The congruence decoded from (F.1). -/
def SumRow (v : ZMod L → ℝ) (z : ℝ) (p : ZMod L × ZMod L) : Prop :=
  Integral (v (p.1 + p.2) - v p.1 - v p.2 + carry p.1 p.2 * z)

/-- The congruence decoded from (F.2) or (F.3), for designated shift s. -/
def ShiftRow (v : ZMod L → ℝ) (z : ℝ) (s : ZMod L) (w : ℝ) (x : ZMod L) : Prop :=
  Integral (v (x + s) - v x + carry x s * z - w)

/-- The range bound obtained from (F.4). -/
def Small (v : ZMod L → ℝ) (x : ZMod L) : Prop := |v x| ≤ 1 / 20

/-- The twist-corrected representative. -/
def beta (v : ZMod L → ℝ) (z : ℝ) (x : ZMod L) : ℝ :=
  v x - (x.val : ℝ) * (z / L)

private theorem unwrap {a b c d : ℝ} (ha : |a| ≤ 1 / 20) (hb : |b| ≤ 1 / 20)
    (hc : |c| ≤ 1 / 20) (hd : |d| ≤ 1 / 2) (h : Integral (a - b - c + d)) :
    a - b - c + d = 0 := by
  obtain ⟨k, hk⟩ := h
  have hl : (-1 : ℝ) < (k : ℝ) := by
    linarith only [hk, (abs_le.mp ha).1, (abs_le.mp hb).2, (abs_le.mp hc).2, (abs_le.mp hd).1]
  have hu : (k : ℝ) < 1 := by
    linarith only [hk, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hc).1, (abs_le.mp hd).2]
  have h₁ : -1 < k := by exact_mod_cast hl
  have h₂ : k < 1 := by exact_mod_cast hu
  rw [hk, show k = 0 by omega, Int.cast_zero]

omit [NeZero L] in
private theorem bounded_twist {z : ℝ} (hz : |z| ≤ 1 / 2) (a b : ZMod L) :
    |carry a b * z| ≤ 1 / 2 := by
  unfold carry
  split
  · rwa [one_mul]
  · norm_num

private theorem scaled_carry (z : ℝ) (x y : ZMod L) :
    ((x + y).val : ℝ) * (z / L) + carry x y * z =
      (x.val : ℝ) * (z / L) + (y.val : ℝ) * (z / L) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [← add_mul, ← carry_identity, add_mul]
  congr 1
  field_simp
  ring

theorem good_sum {v : ZMod L → ℝ} {z : ℝ} (hz : |z| ≤ 1 / 2) (p : ZMod L × ZMod L)
    (h : SumRow v z p) (h₁ : Small v p.1) (h₂ : Small v p.2) (h₃ : Small v (p.1 + p.2)) :
    beta v z p.1 + beta v z p.2 = beta v z (p.1 + p.2) := by
  have hu := unwrap h₃ h₁ h₂ (bounded_twist hz p.1 p.2) h
  unfold beta
  linarith only [hu, scaled_carry z p.1 p.2]

theorem good_shift {v : ZMod L → ℝ} {z w : ℝ} (hz : |z| ≤ 1 / 2) (hw : |w| < 1 / 200)
    (s x : ZMod L) (h : ShiftRow v z s w x) (h₁ : Small v x) (h₂ : Small v (x + s)) :
    beta v z (x + s) - beta v z x = w - (s.val : ℝ) * (z / L) := by
  have hw' : |w| ≤ 1 / 20 := by linarith only [hw]
  have hh : Integral (v (x + s) - v x - w + carry x s * z) := by
    rw [show v (x + s) - v x - w + carry x s * z =
      v (x + s) - v x + carry x s * z - w by ring]
    exact h
  have hu := unwrap h₂ h₁ hw' (bounded_twist hz x s) hh
  unfold beta
  linarith only [hu, scaled_carry z x s]

private theorem second_count (P : ZMod L → Prop) :
    failures (fun p : ZMod L × ZMod L => P p.2) = failures P * L := by
  rw [failures_prod]
  change ∑ _x : ZMod L, failures P = failures P * L
  rw [sum_const, card_univ, Nat.nsmul_eq_mul, ZMod.card, Nat.mul_comm]

private theorem first_count (P : ZMod L → Prop) :
    failures (fun p : ZMod L × ZMod L => P p.1) = failures P * L :=
  (failures_equiv (Equiv.prodComm (ZMod L) (ZMod L)) (fun p => P p.2)).trans (second_count P)

private theorem sum_count (P : ZMod L → Prop) :
    failures (fun p : ZMod L × ZMod L => P (p.1 + p.2)) = failures P * L := by
  have he (x : ZMod L) : failures (fun y => P (x + y)) = failures P :=
    failures_equiv (Equiv.addLeft x) P
  rw [failures_prod]
  simp only [he, sum_const, card_univ, Nat.nsmul_eq_mul, ZMod.card]
  rw [Nat.mul_comm]

/-- Decoding a designated shift. Strict error bounds of 1/24 per test suffice. -/
theorem shift_identity {v : ZMod L → ℝ} {z w : ℝ} (s : ZMod L)
    (hz : |z| ≤ 1 / 2) (hw : |w| < 1 / 200)
    (hS : 24 * failures (SumRow v z) < L * L)
    (hT : 24 * failures (ShiftRow v z s w) < L)
    (hR : 24 * failures (Small v) < L) :
    w = (s.val : ℝ) * (z / L) := by
  let A : ZMod L × ZMod L → Prop := fun p => Small v p.1
  let B : ZMod L × ZMod L → Prop := fun p => Small v p.2
  let C : ZMod L × ZMod L → Prop := fun p => Small v (p.1 + p.2)
  let S := fun p => SumRow v z p ∧ A p ∧ B p ∧ C p
  let T := fun x => ShiftRow v z s w x ∧ Small v x ∧ Small v (x + s)
  have hA : failures A = failures (Small v) * L := first_count _
  have hB : failures B = failures (Small v) * L := second_count _
  have hC : failures C = failures (Small v) * L := sum_count _
  have hsb : failures S ≤ failures (SumRow v z) + 3 * (failures (Small v) * L) := by
    have h₁ := failures_and B C
    have h₂ := failures_and A (fun p => B p ∧ C p)
    have h₃ := failures_and (SumRow v z) (fun p => A p ∧ B p ∧ C p)
    unfold S
    omega
  have htb : failures T ≤ failures (ShiftRow v z s w) + 2 * failures (Small v) := by
    have h₀ : failures (fun x => Small v (x + s)) = failures (Small v) :=
      failures_equiv (Equiv.addRight s) (Small v)
    have h₁ := failures_and (Small v) (fun x => Small v (x + s))
    have h₂ := failures_and (ShiftRow v z s w) (fun x => Small v x ∧ Small v (x + s))
    unfold T
    omega
  have hL := Nat.pos_of_ne_zero (NeZero.ne L)
  have hRL := Nat.mul_lt_mul_of_pos_right hR hL
  have hTL := Nat.mul_lt_mul_of_pos_right hT hL
  have htbl := Nat.mul_le_mul_right L htb
  rw [Nat.mul_assoc] at hRL hTL
  rw [Nat.add_mul, Nat.mul_assoc] at htbl
  have hs : 6 * failures S < L * L := by omega
  have ht : 4 * failures S + failures T * L < L * L := by omega
  obtain ⟨x, hx, he⟩ := Valuation.constant_from_step s (beta v z) (beta v z) (beta v z)
    S T (fun p hp => good_sum hz p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2) hs ht
  have hi := good_shift hz hw s x hx.1 hx.2.1 hx.2.2
  linarith only [hi, he]

/-- Primary F.1(ii) after Fourier decoding. The conclusion is over the reals.
No assumption that L is a power of two is needed. -/
theorem decoded_coefficient {E : ℕ} {v : ZMod L → ℝ} {z wd wy : ℝ} (hL : 1 < L) (hE : E < L)
    (hz : |z| ≤ 1 / 2) (hd : |wd| < 1 / 200) (hy : |wy| < 1 / 200)
    (hS : 24 * failures (SumRow v z) < L * L)
    (hD : 24 * failures (ShiftRow v z 1 wd) < L)
    (hY : 24 * failures (ShiftRow v z (E : ZMod L) wy) < L)
    (hR : 24 * failures (Small v) < L) :
    wy = (E : ℝ) * wd := by
  have h₁ := shift_identity 1 hz hd hS hD hR
  have h₂ := shift_identity (E : ZMod L) hz hy hS hY hR
  rw [ZMod.val_one'' (show L ≠ 1 by omega), Nat.cast_one, one_mul] at h₁
  rw [ZMod.val_natCast_of_lt hE] at h₂
  rw [h₁, h₂]

end LinearTest.Coefficient
