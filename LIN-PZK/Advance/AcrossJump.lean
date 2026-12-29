import Advance.AcrossCost

/-! # Quantitative transfer along a partly defined component match

The arbitrary values on unmatched points are charged to the missed mass.
The intertwining estimate needs no additional loss, since the square
metric already charges both missing endpoints. -/
noncomputable section
namespace LinearTest.Path
open Equiv ExpanderMass
open scoped Classical

variable {X Y Z H : Type} [Nonempty Y] (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z)

def jump : X → Y := Function.invFun f ∘ U ∘ e

theorem jump_eq {x : X} {y : Y} (h : U (e x) = f y) : jump e f U x = y := by
  change Function.invFun f (U (e x)) = y
  rw [h]
  exact Function.leftInverse_invFun f.injective y

theorem jump_hits {x : X} (h : x ∈ hits e f U) : f (jump e f U x) = U (e x) := by
  obtain ⟨y,hy⟩ := h
  rw [jump_eq e f U hy.symm,hy]

theorem jump_return [Nonempty X] {x : X} (h : x ∈ hits e f U) :
    jump f e U⁻¹ (jump e f U x) = x :=
  jump_eq f e U⁻¹ (by rw [jump_hits e f U h,Perm.inv_apply_self])

variable [Fintype X]

theorem jump_metric (W : Perm X) (V : Perm Y) :
    density {x | V (jump e f U x) ≠ jump e f U (W x)} ≤ metric e f U W V := by
  apply Decomp.mono
  rintro x hx ⟨y,hy,hz⟩
  exact hx (by rw [jump_eq e f U hy,jump_eq e f U hz])

theorem jump_compare (r : Z → H) (s : X → H) :
    density {x | r (f (jump e f U x)) ≠ s x} ≤
      density (hits e f U)ᶜ + density {x | r (U (e x)) ≠ s x} := by
  apply density_union_bound
  intro x hx
  by_cases hh : x ∈ hits e f U
  · exact Or.inr (fun he => hx ((congrArg r (jump_hits e f U hh)).trans he))
  · exact Or.inl hh

theorem jump_color (r : Z → H) :
    density {x | r (f (jump e f U x)) ≠ r (e x)} ≤
      density (hits e f U)ᶜ + density {x | r (U (e x)) ≠ r (e x)} :=
  jump_compare e f U r (fun x => r (e x))

variable [Fintype Y] [Nonempty X]

theorem jump_pull (S : Set Y) :
    density (jump e f U ⁻¹' S) ≤
      density (hits e f U)ᶜ + (Fintype.card Y : ℝ) / Fintype.card X * density S := by
  let A := hits e f U ∩ (jump e f U ⁻¹' S)
  have hb : density A ≤ (Fintype.card Y : ℝ) / Fintype.card X * density S :=
    pull_bound e f U A S fun x hx => ⟨_,hx.2,(jump_hits e f U hx.1).symm⟩
  refine (density_union_bound ?_).trans (add_le_add le_rfl hb)
  intro x hx
  by_cases hh : x ∈ hits e f U
  · exact Or.inr ⟨hh,hx⟩
  · exact Or.inl hh

theorem jump_reverse (S : Set Y) :
    density S ≤ density (hits f e U⁻¹)ᶜ +
      (Fintype.card X : ℝ) / Fintype.card Y * density (jump e f U ⁻¹' S) := by
  let A := hits f e U⁻¹ ∩ S
  have hb : density A ≤ (Fintype.card X : ℝ) / Fintype.card Y * density (jump e f U ⁻¹' S) := by
    apply pull_bound f e U⁻¹
    intro y hy
    refine ⟨jump f e U⁻¹ y,?_,(jump_hits f e U⁻¹ hy.1).symm⟩
    have hr := jump_return f e U⁻¹ hy.1
    rw [inv_inv] at hr
    change jump e f U (jump f e U⁻¹ y) ∈ S
    rw [hr]
    exact hy.2
  refine (density_union_bound ?_).trans (add_le_add le_rfl hb)
  intro y hy
  by_cases hh : y ∈ hits f e U⁻¹
  · exact Or.inr ⟨hh,hy⟩
  · exact Or.inl hh

end LinearTest.Path
