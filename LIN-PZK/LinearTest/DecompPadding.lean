import LinearTest.RankedPorts
import LinearTest.DecompGraph

/-! # Completing partially identified chambers (P §5, pp. 20–21)
Keep every identified corner in its original position in V × Q.
Put the holes in a second copy of the same product. The estimates below
are uniform over all choices of the injection into this second copy.
-/
noncomputable section
namespace LinearTest.BitGame
open ExpanderMass Equiv Finset
open scoped Classical BigOperators

structure Padding (V Q : Type) [Fintype V] [Fintype Q] (n : ℕ) where
  old : Set (Fin n)
  kept : old ↪ V × Q
  holes : Fintype.card (↥(oldᶜ : Set (Fin n))) ≤ Fintype.card (V × Q)
  large : Fintype.card V * Fintype.card Q ≤ 2 * n

namespace Padding
variable {V Q : Type} [Fintype V] [Fintype Q] {n : ℕ}

theorem injection_sum {X Y : Type} [Fintype X] [Fintype Y] (e : X ↪ Y)
    (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) : ∑ x, f (e x) ≤ ∑ y, f y := by
  rw [← sum_image (f := f) (s := univ) (g := e) e.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf y)

variable (P : Padding V Q n)

def fill : (↥(P.oldᶜ : Set (Fin n))) ↪ V × Q :=
  Classical.choice (Function.Embedding.nonempty_of_card_le P.holes)

def both : Fin n ↪ Bool × (V × Q) where
  toFun j := if h : j ∈ P.old then (false,P.kept ⟨j,h⟩) else (true,P.fill ⟨j,h⟩)
  inj' := by
    intro j k he
    dsimp only at he
    split at he <;> split at he
    · exact congrArg Subtype.val (P.kept.injective (Prod.mk.inj he).2)
    · exact Bool.false_ne_true (Prod.mk.inj he).1 |>.elim
    · exact Bool.false_ne_true (Prod.mk.inj he).1.symm |>.elim
    · exact congrArg Subtype.val (P.fill.injective (Prod.mk.inj he).2)

def project (j : Fin n) : V := (P.both j).2.1

theorem project_kept (j : P.old) : P.project j = (P.kept j).1 := by
  simp [project,both,j.property]

include P in
theorem positive [Nonempty V] [Nonempty Q] : 0 < n := by
  have hp := lt_of_lt_of_le (Nat.mul_pos (Fintype.card_pos (α := V))
    (Fintype.card_pos (α := Q))) P.large
  omega

theorem mean_le (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (Fintype.card V : ℝ) * (𝔼 j, f (P.project j)) ≤ 4 * ∑ v, f v := by
  have hs := injection_sum P.both (fun b => f b.2.1) (fun _ => hf _)
  change (∑ j, f (P.project j)) ≤ ∑ b : Bool × (V × Q), f b.2.1 at hs
  rw [Fintype.sum_prod_type] at hs
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,
    ← mul_sum,Nat.cast_ofNat] at hs
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← mul_div_assoc]
  by_cases hz : n = 0
  · rw [(show (n:ℝ) = 0 by exact_mod_cast hz),div_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hf _)
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr
  have hl : (Fintype.card V : ℝ) * Fintype.card Q ≤ 2 * (n:ℝ) := by exact_mod_cast P.large
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  have hn : 0 ≤ ∑ v, f v := sum_nonneg fun v _ => hf v
  linarith only [mul_le_mul_of_nonneg_right hl hn]

/-- Changing the values on holes affects a test on a point and its
translate only at holes or their preimages under the permutation. -/
theorem hole_error {Z : Type} (p : Perm (Fin n)) (f g : Fin n → Z)
    (he : ∀ x ∈ P.old, f x = g x) (test : Z → Z → Prop) :
    density {x | test (g x) (g (p x))} ≤
      density {x | test (f x) (f (p x))} + 2 * density P.oldᶜ := by
  have ht : density (P.oldᶜ ∪ p ⁻¹' P.oldᶜ) ≤ 2 * density P.oldᶜ := by
    have h := density_union_bound (Set.Subset.rfl (s := P.oldᶜ ∪ p ⁻¹' P.oldᶜ))
    rw [Decomp.pull_perm] at h
    simpa only [two_mul] using h
  refine le_trans ?_ (add_le_add le_rfl ht)
  apply density_union_bound
  intro x hx
  by_cases h : x ∈ P.old
  · by_cases h' : p x ∈ P.old
    · exact Or.inl (show test (f x) (f (p x)) by rw [he x h,he (p x) h'];exact hx)
    · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl h)

end Padding
end LinearTest.BitGame
