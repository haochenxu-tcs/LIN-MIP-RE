import LinearTest.StabilityCore

/-!
# Pointwise control of the whole stabilizer (P §5, p. 18)

Two successful comparisons at a and ab imply that b fixes the source
exactly when it fixes the target. This uses injectivity in one direction.
Thus the loss bound is independent of the size of the acting group.
-/
noncomputable section
namespace LinearTest.Stabilizer
open Stability Finset Equiv
open scoped BigOperators Classical

variable {H X Y : Type} [Group H] (π : H →* Perm Y)

def stab (y : Y) : Set H := {b | π b y = y}

def Free (y : Y) : Prop := ∀ b : H, π b y = y → b = 1

theorem free_iff (y : Y) : Free π y ↔ stab π y = {1} := by
  constructor
  · intro h
    ext b
    change π b y = y ↔ b = 1
    exact ⟨h b,fun he => by rw [he,map_one]; rfl⟩
  · intro h b hb
    exact (show b ∈ ({1} : Set H) from h ▸ (show b ∈ stab π y from hb))

theorem free_move (a : H) (y : Y) (h : Free π y) : Free π (π a y) := by
  intro b hb
  have he : π (a⁻¹*b*a) y = y := by
    rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,hb,Perm.inv_apply_self]
  have ha := h _ he
  rw [mul_assoc,inv_mul_eq_one] at ha
  exact mul_right_cancel (show b*a = 1*a by rw [one_mul,← ha])

def loss (T : Perm Y) (y z : Y) (a : H) := fail (T (π a y)) (π a z)

theorem pair (T : Perm Y) (y z : Y) (a b : H) (ha : T (π a y) = π a z)
    (hb : T (π (a*b) y) = π (a*b) z) : b ∈ stab π y ↔ b ∈ stab π z := by
  rw [map_mul,Perm.mul_apply,Perm.mul_apply] at hb
  change π b y = y ↔ π b z = z
  rw [← (π a).injective.eq_iff,← T.injective.eq_iff,hb,ha,
    (π a).injective.eq_iff]

variable [Fintype H]

theorem point (T : Perm Y) (y z : Y) :
    fail (stab π y) (stab π z) ≤ 2 * (𝔼 a, loss π T y z a) := by
  by_cases h : stab π y = stab π z
  · rw [h,fail_self]
    exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => fail_nonneg _ _)
  obtain ⟨b,hb⟩ : ∃ b, ¬(b ∈ stab π y ↔ b ∈ stab π z) := by
    by_contra! hn
    exact h (Set.ext hn)
  have hi (a) : 1 ≤ loss π T y z a + loss π T y z (a*b) := by
    by_cases ha : T (π a y) = π a z
    · have hn : T (π (a*b) y) ≠ π (a*b) z := fun hh => hb (pair π T y z a b ha hh)
      rw [loss,loss,fail_ne hn]
      exact le_add_of_nonneg_left (fail_nonneg _ _)
    · rw [loss,loss,fail_ne ha]
      exact le_add_of_nonneg_right (fail_nonneg _ _)
  have ht : (𝔼 a, loss π T y z (a*b)) = 𝔼 a, loss π T y z a :=
    Fintype.expect_equiv (Equiv.mulRight b) _ _ (fun _ => rfl)
  have he := expect_le_expect (s := univ) (fun a _ => hi a)
  rwa [Fintype.expect_const,expect_add_distrib,ht,← two_mul,← fail_ne h] at he

variable [Fintype X] (e : X ↪ Y)

def error (s : Perm X) (T : Perm Y) := 𝔼 a, 𝔼 x, loss π T (e x) (e (s x)) a

theorem mean (s : Perm X) (T : Perm Y) :
    (𝔼 x, fail (stab π (e x)) (stab π (e (s x)))) ≤ 2 * error π e s T := by
  rw [error,expect_comm,mul_expect]
  exact expect_le_expect fun x _ => point π T (e x) (e (s x))

end LinearTest.Stabilizer
