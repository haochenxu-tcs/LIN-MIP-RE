import Advance.AcrossSiteCost
import Advance.MaskCell
import Recovery.FrCoverage
/-! Separation on the original component forces agreement with a
transported label. The commutator is observed on the repaired links. -/
noncomputable section
namespace LinearTest.Path
open Equiv ExpanderMass BitGame Character
open scoped Classical

variable {X Z : Type} [Fintype X] (e : X ↪ Z) (R U : Perm Z) (a b : Perm X)

theorem site_sep :
    Hamming.d a b ≤ siteError e (U⁻¹ * R * (U⁻¹)⁻¹) a + siteError e R b +
      density {x | (U * R) (e x) ≠ (R * U) (e x)} := by
  have hs : Hamming.d a b ≤ siteError e (U⁻¹ * R * (U⁻¹)⁻¹) a +
      (siteError e R b + density {x | (U * R) (e x) ≠ (R * U) (e x)}) := by
    refine (density_union_bound (t := {x | (U⁻¹ * R * (U⁻¹)⁻¹) (e x) ≠ e (a x)})
      (w := {x | R (e x) ≠ e (b x)} ∪ {x | (U * R) (e x) ≠ (R * U) (e x)}) ?_).trans
        (add_le_add le_rfl (density_union_bound (fun _ h => h)))
    intro x hx
    by_contra h
    simp only [Set.mem_setOf_eq,Set.mem_union,not_or,not_not,inv_inv,Perm.mul_apply] at h
    apply hx
    apply e.injective
    rw [← h.1,← h.2.1,← h.2.2,Perm.inv_apply_self]
  rwa [add_assoc]

variable {m : ℕ} (j : Fin m → X) (v : Fin m → Z) {ε : ℝ}

theorem site_sep_links (hv : ∀ i, v i = e (j i))
    (hl : ∀ A, density A ≤ density (j ⁻¹' A) + ε) :
    Hamming.d a b ≤ siteError e (U⁻¹ * R * (U⁻¹)⁻¹) a + siteError e R b +
      ((ham ((U * R) ∘ v) ((R * U) ∘ v):ℝ) / m + ε) := by
  rw [fraction_eq]
  have he : v = e ∘ j := funext hv
  rw [he]
  exact (site_sep e R U a b).trans (add_le_add le_rfl (hl _))

end LinearTest.Path
