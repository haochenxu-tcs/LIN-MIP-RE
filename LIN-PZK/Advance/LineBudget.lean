import Advance.LineAmbient
import Advance.UnitFree

/-! # Cost of incomplete coverage in the normalized ambient trace -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

variable {I Z : Type} [Fintype I] [Fintype Z]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z} {f : ∀ i, Y i ↪ Z}

open ExpanderMass

theorem missing_fraction [Nonempty Z] (he : Halo.Separate e) :
    density (Halo.missing e) = 1 - (∑ i, (Fintype.card (X i) : ℝ)) / Fintype.card Z := by
  let g := fun p : Σ i, X i => e p.1 p.2
  have hi : Function.Injective g := Halo.separate_inj e he
  have hs : Halo.missing e = (Set.range g)ᶜ := by
    ext z
    simp [Halo.missing,g,Set.mem_range]
  have hp : points (Set.range g) = univ.image g := by ext; simp [Set.mem_range]
  rw [hs,density_compl,density,hp,card_image_of_injective _ hi,card_univ,Fintype.card_sigma,
    Nat.cast_sum]

theorem normalized_cost [Nonempty Z] [DecidableEq Z] (he : Halo.Separate e)
    {t : ℝ} (ht : 0 ≤ t) {M N : Matrix Z Z ℂ}
    (h : ‖M-N‖^2 ≤ 4 * ((Fintype.card Z : ℝ) - (∑ i, (Fintype.card (X i) : ℝ)) +
      3 * ∑ i, t * Fintype.card (X i))) :
    Internal.delta M N ^2 ≤ 4 * (density (Halo.missing e) + 3*t) := by
  have hp : (0:ℝ) < Fintype.card Z := by positivity
  have hs := missing_fraction he
  have hn := density_nonneg (Halo.missing e)
  rw [hs,sub_nonneg,div_le_iff₀ hp,one_mul] at hn
  rw [Internal.delta,div_pow,Real.sq_sqrt hp.le,hs,div_le_iff₀ hp,mul_assoc,add_mul,sub_mul,
    div_mul_cancel₀ _ hp.ne',one_mul]
  rw [← Finset.mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left hn ht]

end LinearTest.Path
