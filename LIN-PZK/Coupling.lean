import Sampling
import Mathlib.Logic.Equiv.Basic

/-!
# Implementing a prescribed row law with any ordering of equally likely tapes

If two samplers have the same bit budget and row distribution, they differ by
a permutation of their tapes. The permutation need never be computed by either
sampler.
-/

noncomputable section
namespace PZK.Sampling
open Finset
open scoped Classical BigOperators

variable {R : Type*} {k l : ℕ}

variable {A D : Type*} [Fintype A] [Fintype D]

private theorem frequency (f : A → R) (r : R) :
    (Fintype.card {b // f b = r} : ℝ) =
      (Fintype.card A : ℝ) * (𝔼 b, if f b = r then (1:ℝ) else 0) := by
  rw [Fintype.card_mul_expect, Fintype.card_subtype, ← sum_filter]
  simp

theorem couple (f : A → R) (g : D → R) (he : Fintype.card A = Fintype.card D)
    (h : ∀ cost : R → ℝ, (𝔼 t, cost (f t)) = 𝔼 t, cost (g t)) :
    ∃ coins : A ≃ D, ∀ t, f t = g (coins t) := by
  have hf (r : R) : Fintype.card {a // f a = r} = Fintype.card {b // g b = r} := by
    apply Nat.cast_injective (R := ℝ)
    rw [frequency f r, frequency g r, h (fun x => if x = r then 1 else 0), he]
  let e (r : R) := Fintype.equivOfCardEq (hf r)
  exact ⟨Equiv.ofFiberEquiv e, fun t => (Equiv.ofFiberEquiv_map e t).symm⟩

theorem couple_tapes (f : Tape k → R) (g : Tape l → R) (he : k = l)
    (h : ∀ cost : R → ℝ, (𝔼 t, cost (f t)) = 𝔼 t, cost (g t)) :
    ∃ coins : Tape k ≃ Tape l, ∀ t, f t = g (coins t) :=
  couple f g (by rw [he]) h

theorem ExactSlots.couple {B : R → Type*} [∀ r, Fintype (B r)] {base : Tape k → R}
    {f g : Tape (k+8) → NewRow B} (hf : ExactSlots B base f) (hg : ExactSlots B base g) :
    ∃ coins : Tape (k+8) ≃ Tape (k+8), ∀ t, f t = g (coins t) :=
  Sampling.couple f g rfl fun cost => (hf cost).trans (hg cost).symm

end PZK.Sampling
