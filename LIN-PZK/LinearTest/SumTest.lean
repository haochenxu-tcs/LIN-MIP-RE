import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Stability of the sum identity (primary B.1, accompanying 3.1)

All probabilities are represented by counts with denominators cleared.
In particular this does not require finiteness of the target group.
-/

namespace LinearTest

open Finset
open scoped Classical

section Counting

variable {G : Type*} [Fintype G]

/-- Number of inputs on which a predicate fails. -/
noncomputable def failures (P : G → Prop) : ℕ := (univ.filter (fun x => ¬ P x)).card

theorem failures_mono {P Q : G → Prop} (h : ∀ x, P x → Q x) :
    failures Q ≤ failures P := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, fun hp => (mem_filter.mp hx).2 (h x hp)⟩

theorem failures_equiv {H : Type*} [Fintype H] (e : G ≃ H) (P : H → Prop) :
    failures (fun x => P (e x)) = failures P := by
  simp only [failures, card_filter]
  exact e.sum_comp (fun x => if ¬ P x then 1 else 0)

theorem failures_and (P Q : G → Prop) :
    failures (fun x => P x ∧ Q x) ≤ failures P + failures Q := by
  unfold failures
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  simp only [mem_filter] at hx
  by_cases h : P x
  · exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, fun hq => hx.2 ⟨h, hq⟩⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem exists_good_three {P Q R : G → Prop}
    (h : failures P + failures Q + failures R < Fintype.card G) :
    ∃ x, P x ∧ Q x ∧ R x := by
  by_contra hbad
  have h₀ : failures (fun _ : G => False) = Fintype.card G := by simp [failures]
  have h₁ : failures (fun _ : G => False) ≤ failures (fun x => (P x ∧ Q x) ∧ R x) :=
    failures_mono fun x hx => hbad ⟨x, hx.1.1, hx.1.2, hx.2⟩
  have h₂ := failures_and (fun x => P x ∧ Q x) R
  have h₃ := failures_and P Q
  omega

theorem failures_prod {H : Type*} [Fintype H] (P : G × H → Prop) :
    failures P = ∑ x, failures (fun y => P (x, y)) := by
  simp only [failures, card_filter, Fintype.sum_prod_type]

/-- Some fiber has count at most the average, with the denominator cleared. -/
private theorem exists_le_avg_mul [Nonempty G] (f : G → ℕ) (k : ℕ) (h : ∑ i, f i ≤ k) :
    ∃ i, f i * Fintype.card G ≤ k := by
  have hs : ∑ i, f i * Fintype.card G ≤ ∑ _i : G, k := by
    rw [← sum_mul, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_comm (Fintype.card G) k]
    exact Nat.mul_le_mul_right _ h
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨i, hi⟩

end Counting

section Stability

variable {G A : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup A]

/-- For each shift, compare two translated tests on the *same* pair.
Averaging over the second coordinate chooses a frequent increment. -/
private theorem frequent_increment (a b c : G → A) (s : G) :
    ∃ v : A, failures (fun x => a (x + s) - a x = v) * Fintype.card G ≤
      2 * failures (fun p : G × G => a p.1 + b p.2 = c (p.1 + p.2)) := by
  let T : G × G → Prop := fun p => a p.1 + b p.2 = c (p.1 + p.2)
  let L := Equiv.prodCongr (Equiv.addRight s) (Equiv.refl G)
  let R := Equiv.prodCongr (Equiv.refl G) (Equiv.addRight s)
  let D : G × G → Prop := fun p => a (p.1 + s) - a p.1 = b (p.2 + s) - b p.2
  have hD : failures D ≤ 2 * failures T := by
    calc
      failures D ≤ failures (fun p => T (L p) ∧ T (R p)) := by
        apply failures_mono
        rintro ⟨x, y⟩ ⟨h₁, h₂⟩
        change a (x + s) + b y = c (x + s + y) at h₁
        change a x + b (y + s) = c (x + (y + s)) at h₂
        rw [add_assoc, add_comm s y, ← h₂] at h₁
        change a (x + s) - a x = b (y + s) - b y
        calc
          _ = a (x + s) + b y - a x - b y := by abel
          _ = _ := by rw [h₁]; abel
      _ ≤ failures (fun p => T (L p)) + failures (fun p => T (R p)) := failures_and _ _
      _ = 2 * failures T := by rw [failures_equiv, failures_equiv, two_mul]
  have hS : ∑ y, failures (fun x => D (x, y)) ≤ 2 * failures T := by
    rw [failures_prod D] at hD
    simp only [failures, card_filter] at hD ⊢
    rw [sum_comm]
    exact hD
  obtain ⟨y, hy⟩ := exists_le_avg_mul _ _ hS
  exact ⟨b (y + s) - b y, hy⟩

/-- **Stability of the sum identity.** If fewer than one sixth of the pairs
fail the sum identity, the first function agrees with an affine map outside
at most twice the failing fraction. All counts are exact. -/
theorem sum_stability (a b c : G → A)
    (h : 6 * failures (fun p : G × G => a p.1 + b p.2 = c (p.1 + p.2)) <
      Fintype.card G * Fintype.card G) :
    ∃ (H : G →+ A) (z : A), failures (fun x => a x = z + H x) * Fintype.card G ≤
      2 * failures (fun p : G × G => a p.1 + b p.2 = c (p.1 + p.2)) := by
  let m := failures (fun p : G × G => a p.1 + b p.2 = c (p.1 + p.2))
  change 6 * m < _ at h
  let f : G → A := fun s => Classical.choose (frequent_increment a b c s)
  let P : G → G → Prop := fun s x => a (x + s) - a x = f s
  have bound (s : G) : failures (P s) * Fintype.card G ≤ 2 * m :=
    Classical.choose_spec (frequent_increment a b c s)
  -- Force additivity at every pair s,t by intersecting three translated good sets.
  have hadd (s t : G) : f (s + t) = f s + f t := by
    have hb : failures (P (s + t)) + failures (P s) +
        failures (fun x => P t (x + s)) < Fintype.card G := by
      rw [show failures (fun x => P t (x + s)) = failures (P t) from
        failures_equiv (Equiv.addRight s) (P t)]
      apply Nat.lt_of_mul_lt_mul_right (a := Fintype.card G)
      rw [Nat.add_mul, Nat.add_mul]
      have h₁ := bound (s + t)
      have h₂ := bound s
      have h₃ := bound t
      omega
    obtain ⟨x, hx, hs, ht⟩ := exists_good_three hb
    unfold P at hx hs ht
    rw [← hx, ← hs, ← ht, add_assoc]
    abel
  let H : G →+ A :=
    { toFun := f
      map_add' := hadd
      map_zero' := by
        have hz := hadd 0 0
        rw [zero_add] at hz
        exact (add_left_cancel ((add_zero _).trans hz)).symm }
  -- Average the shift estimates in the reverse order to find a common basepoint.
  have hS : ∑ x, failures (fun s => P s x) ≤ 2 * m := by
    have he : ∑ x, failures (fun s => P s x) = ∑ s, failures (P s) := by
      simp only [failures, card_filter]
      rw [sum_comm]
    rw [he]
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := G))
    rw [sum_mul]
    calc
      _ ≤ ∑ _s : G, 2 * m := sum_le_sum fun s _ => bound s
      _ = _ := by rw [sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]
  obtain ⟨x, hx⟩ := exists_le_avg_mul _ _ hS
  refine ⟨H, a x - H x, ?_⟩
  rw [← failures_equiv (Equiv.addLeft x) (fun z => a z = a x - H x + H z)]
  refine le_trans (Nat.mul_le_mul_right _ ?_) hx
  apply failures_mono
  intro s hs
  change a (x + s) - a x = H s at hs
  change a (x + s) = a x - H x + H (x + s)
  rw [map_add, sub_eq_iff_eq_add.mp hs]
  abel

/-- B.1 / 3.1 with an arbitrary real upper bound δ on the failure fraction. -/
theorem sum_stability_fraction (a b c : G → A) {δ : ℝ}
    (h : (failures (fun p : G × G => a p.1 + b p.2 = c (p.1 + p.2)) : ℝ) ≤
      δ * (Fintype.card G : ℝ) ^ 2)
    (hδ : 6 * δ < 1) :
    ∃ (H : G →+ A) (z : A), (failures (fun x => a x = z + H x) : ℝ) ≤
      2 * δ * Fintype.card G := by
  let m := failures (fun p : G × G => a p.1 + b p.2 = c (p.1 + p.2))
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have h₀ : 6 * (m : ℝ) < (Fintype.card G : ℝ) * Fintype.card G := by
    change (m : ℝ) ≤ _ at h
    linarith only [h, mul_lt_mul_of_pos_right hδ (pow_pos hn 2)]
  have h₁ : 6 * m < Fintype.card G * Fintype.card G := by exact_mod_cast h₀
  obtain ⟨H, z, h₂⟩ := sum_stability a b c h₁
  refine ⟨H, z, ?_⟩
  have h₃ : (failures (fun x => a x = z + H x) : ℝ) * Fintype.card G ≤ 2 *
      (failures (fun p : G × G => a p.1 + b p.2 = c (p.1 + p.2)) : ℝ) := by exact_mod_cast h₂
  apply le_of_mul_le_mul_right _ hn
  linarith only [h, h₃]

end Stability

end LinearTest
