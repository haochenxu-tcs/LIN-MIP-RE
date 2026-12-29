import LinearTest.Hamming
import LinearTest.LabelQuotient
import Mathlib.Data.Fintype.Perm

/-!
# Quantitative finite labels for approximate centralizers (P J.3)

Improvement at defect threshold ρ is the input. Expansion supplies the
distance dichotomy on the improved permutations, and the quotient gives
one finite group of labels, including a uniform capture estimate.
-/
noncomputable section
namespace LinearTest.Hamming
open Equiv ExpanderMass

variable {X I : Type} [Fintype X] [Fintype I]

/-- Improvement (J.3) with both target errors set to ε. -/
def Improves (σ : I → Perm X) (C ρ ε : ℝ) : Prop :=
  ∀ b, defect σ b ≤ ρ → ∃ c, defect σ c ≤ ε ∧ d b c ≤ C * defect σ b + ε

theorem finite_labels {σ : I → Perm X} {C ρ ε h : ℝ}
    (hh : 0 < h) (hexp : Expands σ h) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hρ : 2*ε ≤ ρ)
    (hsmall : 2*(2*ε/h) + 2*((2*C+1)*ε) < 1/2)
    (hassoc : 4*((2*C+1)*ε) < 1/2)
    (himp : Improves σ C ρ ε) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H) (u : H → Perm X),
      u 1 = 1 ∧ (∀ a b, d (u (a*b)) (u a * u b) ≤ 2*ε/h + (2*C+1)*ε) ∧
      (∀ a, defect σ (u a) ≤ ε) ∧
      (∀ a b, a ≠ b → 1 - 2*ε/h ≤ d (u a) (u b)) ∧
      ∀ x, defect σ x ≤ ρ → ∃ a, d (u a) x ≤ C*defect σ x + ε + 2*ε/h := by
  classical
  exact LabelQuotient.build invariant (defect σ) (defect_one σ) (defect_inv σ)
    (defect_mul σ) he hc hρ rfl hsmall hassoc (fun _ _ => dichotomy hh hexp) himp

end LinearTest.Hamming
