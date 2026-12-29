import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! Finite disintegration by an arbitrary rank map. Copies of each
item are indexed by its actual finite size. The arbitrary rank type R
need not be finite or countable. -/
noncomputable section
namespace LinearTest.Expand.Regroup
open Finset
open scoped Classical BigOperators

variable {I R : Type} (rank : I → R) (m : I → ℕ)

abbrev Ranks := ↥(Set.range rank)
abbrev Fiber (j : Ranks rank) := {i : I // rank i = j.val}
abbrev X (j : Ranks rank) := Σ i : Fiber rank j, Fin (m i.val)

def flatten : (Σ j : Ranks rank, Fiber rank j) ≃ I where
  toFun x := x.2.val
  invFun i := ⟨⟨rank i,Set.mem_range_self i⟩,⟨i,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨j,hj⟩,⟨i,hi⟩⟩
    change rank i = j at hi
    subst j
    rfl
  right_inv _ := rfl

theorem x_nonempty (hm : ∀ i, 0 < m i) (j : Ranks rank) : Nonempty (X rank m j) := by
  obtain ⟨i,hi⟩ := j.property
  exact ⟨⟨⟨i,hi⟩,⟨0,hm i⟩⟩⟩

variable [Fintype I] [DecidableEq R]

def weight (j : Ranks rank) : ℝ :=
  (Fintype.card (X rank m j) : ℝ) / (∑ i, (m i : ℝ))

theorem weight_nonneg (j : Ranks rank) : 0 ≤ weight rank m j := by
  unfold weight
  positivity

theorem sum_fiber (f : I → ℝ) :
    (∑ j : Ranks rank, ∑ i : Fiber rank j, f i.val) = ∑ i, f i := by
  rw [← (flatten rank).sum_comp f,Fintype.sum_sigma]
  rfl

theorem x_card (j : Ranks rank) :
    (Fintype.card (X rank m j) : ℝ) = ∑ i : Fiber rank j, (m i.val : ℝ) := by
  simp only [X,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]

theorem sum_card : ∑ j : Ranks rank, (Fintype.card (X rank m j) : ℝ) =
    ∑ i, (m i : ℝ) := by
  simp only [x_card]
  exact sum_fiber rank (fun i => (m i : ℝ))

omit [DecidableEq R] in
theorem total_pos [Nonempty I] (hm : ∀ i, 0 < m i) : 0 < ∑ i, (m i : ℝ) :=
  sum_pos (fun i _ => Nat.cast_pos.mpr (hm i)) univ_nonempty

theorem weight_pos [Nonempty I] (hm : ∀ i, 0 < m i) (j : Ranks rank) :
    0 < weight rank m j := by
  letI := x_nonempty rank m hm j
  exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (total_pos m hm)

theorem weight_sum [Nonempty I] (hm : ∀ i, 0 < m i) : ∑ j, weight rank m j = 1 := by
  unfold weight
  rw [← sum_div,sum_card]
  exact div_self (total_pos m hm).ne'

/-- The function may also depend on the particular copy sampled. -/
theorem mixture_indexed (f : ∀ i, Fin (m i) → ℝ) :
    (∑ j : Ranks rank, weight rank m j * (𝔼 x : X rank m j, f x.1.val x.2)) =
    ∑ i, ((m i : ℝ) / (∑ k, (m k : ℝ))) * (𝔼 x, f i x) := by
  have he (i : I) : (m i : ℝ) * (𝔼 x, f i x) = ∑ x, f i x := by
    simpa only [Fintype.card_fin] using Fintype.card_mul_expect (f i)
  simp only [weight,div_mul_eq_mul_div,Fintype.card_mul_expect,he]
  rw [← sum_div,← sum_div]
  simp only [X,Fintype.sum_sigma]
  exact congrArg (fun y => y / (∑ k, (m k : ℝ)))
    (sum_fiber rank (fun i => ∑ x, f i x))

theorem mixture (hm : ∀ i, 0 < m i) (f : I → ℝ) :
    (∑ j : Ranks rank, weight rank m j * (𝔼 x : X rank m j, f x.1.val)) =
    ∑ i, ((m i : ℝ) / (∑ k, (m k : ℝ))) * f i := by
  haveI : ∀ i, Nonempty (Fin (m i)) := fun i => ⟨⟨0,hm i⟩⟩
  simpa only [Fintype.expect_const] using mixture_indexed rank m (fun i _ => f i)

end LinearTest.Expand.Regroup
