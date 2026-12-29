import Advance.UnitClass
import Advance.AcrossSiteCost
import Advance.AcrossAmbient

/-! A finite bound on each original-cell site error. The comparison
matrix lives on the common enlarged space. The label lives in the
original acting group, independently of the chosen coefficients. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter Finset ExpanderMass PanelRepair Expand Matrix
open scoped Classical Topology Matrix
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 4096

section
variable {X Y Z : Type} [Fintype X] [Fintype Y]

private theorem count_preimage (e : X ↪ Z) (f : Y ↪ Z) (s : Set Y) :
    (points (e ⁻¹' (f '' s))).card ≤ (points s).card := by
  rw [← card_image_of_injective _ e.injective,← card_image_of_injective (points s) f.injective]
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,he⟩ := mem_points.mp hx
  exact mem_image.mpr ⟨y,mem_points.mpr hy,he⟩

theorem growth_of_halo [Fintype Z] [Nonempty Z] (e : X ↪ Z) {ε : ℝ}
    (he : density (Set.range e)ᶜ ≤ ε) (hε : ε ≤ 1/2) :
    (Fintype.card Z : ℝ) ≤ 2 * Fintype.card X := by
  have hr : (points (Set.range e)).card = Fintype.card X := by
    have h : points (Set.range e) = univ.map e := by ext; simp [Set.mem_range]
    rw [h,card_map,card_univ]
  rw [density_compl,density,hr] at he
  have hl : (1/2 : ℝ) ≤ (Fintype.card X : ℝ) / Fintype.card Z := by linarith
  have hh := (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card Z)).mp hl
  linarith

end

section
variable {I J X Z Ω : Type} [Fintype I] [Fintype X] [Nonempty X]
    {σ : I → Perm X} {δ h ε : ℝ} {M : Marks J I X σ δ}
    (R : Tile M h ε)

theorem Tile.site_charge (e : X ↪ Z) (g : Z ↪ Ω) (put : R.Z ↪ Ω)
    (V : Perm Z) (U : Perm Ω) (hg : ∀ x, g (e x) = put (R.e x))
    (hU : ∀ z, U (g z) = g (V z)) (a : M.A) :
    (Fintype.card X : ℝ) * siteError e V (M.V a) ≤ ε * Fintype.card X +
      ((univ.filter fun y : ↥R.Y => U (put y.val) ≠ put (R.act.act a y).val).card : ℝ) := by
  let D : Set X := {x | ¬∃ hx : R.e x ∈ R.Y,
    (R.act.act a ⟨R.e x,hx⟩).val = R.e (M.V a x)}
  let E : Set ↥R.Y := {y | U (put y.val) ≠ put (R.act.act a y).val}
  let f : ↥R.Y ↪ R.Z := Function.Embedding.subtype _
  let A := R.e ⁻¹' (f '' E)
  have ht : siteError e V (M.V a) ≤ density D + density A := by
    apply density_union_bound
    intro x hx
    by_cases hd : x ∈ D
    · exact Or.inl hd
    right
    obtain ⟨hy,he⟩ := not_not.mp hd
    refine ⟨⟨R.e x,hy⟩,?_,rfl⟩
    intro hw
    apply hx
    apply g.injective
    rw [← hU,hg,hg]
    exact hw.trans (congrArg put he)
  have hk : density A * (Fintype.card X : ℝ) ≤ (points E).card := by
    rw [density,div_mul_cancel₀ _ (by positivity : (Fintype.card X : ℝ) ≠ 0)]
    exact Nat.cast_le.mpr (count_preimage R.e f E)
  have hv : density D ≤ ε := R.marks a
  rw [mul_comm]
  have hh := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))
  rw [add_mul] at hh
  have he : points E = univ.filter (fun y : ↥R.Y => U (put y.val) ≠ put (R.act.act a y).val) := by
    ext y
    simp only [mem_points,E,Set.mem_setOf_eq,mem_filter,mem_univ,true_and]
  rw [he] at hk
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)) hk)

end
end LinearTest.Path
