import LinearTest.Signal
import LinearTest.Sampling

/-!
# Marker multiplication from sampled native words

A lower bound on the sampling probability of each formal multiplication
relator transfers the mean squared error to the whole multiplication table.
Different pairs may give the same word. The lower bound is a statement about
lists of letters before assigning any matrices.
-/

noncomputable section
namespace LinearTest.MarkerWord
open Matrix Finset Words HS
open Parity (Bits)
open scoped MatrixGroups BigOperators Classical

variable {I : Type} {t : ℕ} {R : Type*} [CommRing R] {c : ℝ}

/-- Sampling coverage, counting repeated tapes. -/
def Covers (w : Bits t → List I) (a : SL(2,R) → List I) (c : ℝ) : Prop :=
  ∀ u v, c ≤ (𝔼 z, if w z = a u ++ a v ++ (a (u*v)).reverse then (1 : ℝ) else 0)

variable {w : Bits t → List I} {a : SL(2,R) → List I}

theorem pointwise {v : List I} (hc : 0 < c)
    (hv : c ≤ (𝔼 z, if w z = v then (1 : ℝ) else 0))
    (f : List I → ℝ) (hn : 0 ≤ f v) :
    f v ≤ Real.sqrt ((𝔼 z, f (w z)^2) / c) := by
  have h : f v ^ 2 ≤ (𝔼 z, f (w z)^2) / c := by
    apply (le_div_iff₀ hc).mpr
    apply (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    rw [mul_expect]
    refine expect_le_expect fun z _ => ?_
    split
    · rename_i hz
      rw [hz, mul_one]
    · rw [mul_zero]
      exact sq_nonneg _
  exact (Real.sqrt_sq hn).symm.le.trans (Real.sqrt_le_sqrt h)

section Words
variable {G : Type*} [Group G] (Y : I → G)

theorem append (v l : List I) : word Y (v ++ l) = word Y v * word Y l := by
  induction v with
  | nil => simp [word]
  | cons i v ih => simp only [List.cons_append, word, ih, mul_assoc]

theorem reverse (hY : ∀ i, Y i * Y i = 1) (v : List I) :
    word Y v.reverse = (word Y v)⁻¹ := by
  induction v with
  | nil => simp [word]
  | cons i v ih =>
    rw [List.reverse_cons, append, ih, word, word, mul_one, word, _root_.mul_inv_rev,
      inv_eq_of_mul_eq_one_right (hY i)]

def rho (a : SL(2,R) → List I) (u : SL(2,R)) : G := word Y (a u)

end Words

variable {n : Type*} [Fintype n] [DecidableEq n]
    (Y : I → unitaryGroup n ℂ) (hY : ∀ i, Y i * Y i = 1) (hc : 0 < c) (hcov : Covers w a c)
include hY hc hcov

/-- One estimate applies to every pair of marker elements. -/
theorem multiplicative (u v : SL(2,R)) :
    dist₂ (rho Y a u * rho Y a v) (rho Y a (u*v)) ≤
      Real.sqrt ((𝔼 z, dist₂ (word Y (w z)) 1 ^ 2) / c) := by
  have h := pointwise hc (hcov u v) (fun l => dist₂ (word Y l) 1) (invariant.nonneg _ _)
  dsimp only at h
  rw [append, append, reverse Y hY] at h
  unfold rho
  rw [← invariant.right ((word Y (a (u*v)))⁻¹), mul_inv_cancel]
  exact h

/-- The pin uses the same native letter as the central element of the table. -/
theorem pinned [Nonempty n] {i : I} (hi : a (Signal.center R) = [i]) :
    2 ≤ 6 * dist₂ (rho Y a (Signal.upper R)) 1 +
      9 * Real.sqrt ((𝔼 z, dist₂ (word Y (w z)) 1 ^ 2) / c) +
      dist₂ (Y i) Signal.negId := by
  have h := Signal.pinned R (rho Y a) (multiplicative Y hY hc hcov)
  have he : rho Y a (Signal.center R) = Y i := by rw [rho, hi, word, word, mul_one]
  rw [he, invariant.symm Signal.negId] at h
  exact h

end LinearTest.MarkerWord
