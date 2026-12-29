import LinearTest.StabilityOrbit
import LinearTest.StabilityEstimate

/-!
# Flexible stability of permutations for all laws (P A1)

The old points enter the enlargement by an embedding. A good point
is sent to its orbit class. Each remaining point receives a separate
fixed point. The resulting action is independent of the law.
-/

noncomputable section
namespace LinearTest.Stability
open Finset
open scoped BigOperators Classical

variable {F X Y : Type} [Group F] [Fintype F] (V : F → Equiv.Perm X) (t : ℝ)

private def fixExtra (W : F →* Equiv.Perm Y) (B : Type) : F →* Equiv.Perm (Y ⊕ B) where
  toFun h := Equiv.sumCongr (W h) (Equiv.refl B)
  map_one' := by
    apply Equiv.Perm.ext
    rintro (i|i)
    · rw [map_one]; rfl
    · rfl
  map_mul' g h := by
    apply Equiv.Perm.ext
    rintro (i|i)
    · rw [map_mul]; rfl
    · rfl

private theorem adjoin (a : {x // Good V t x} → Y) (ha : Function.Injective a)
    (A : F →* Equiv.Perm Y)
    (hA : ∀ h x (hx : Good V t x) (hy : Good V t (V h x)), err V x h ≤ t →
      A h (a ⟨x,hx⟩) = a ⟨V h x,hy⟩) :
    ∃ (e : X ↪ (Y ⊕ {x // ¬ Good V t x})) (W : F →* Equiv.Perm (Y ⊕ {x // ¬ Good V t x})),
      ∀ h x, Good V t x → Good V t (V h x) → err V x h ≤ t → W h (e x) = e (V h x) := by
  let B := {x // ¬ Good V t x}
  let f : X → Y ⊕ B := fun x =>
    if hx : Good V t x then .inl (a ⟨x,hx⟩) else .inr ⟨x,hx⟩
  have hf : Function.Injective f := by
    intro x y he
    unfold f at he
    split at he <;> split at he
    · exact congrArg Subtype.val (ha (Sum.inl.inj he))
    · contradiction
    · contradiction
    · exact congrArg Subtype.val (Sum.inr.inj he)
  refine ⟨⟨f,hf⟩,fixExtra A B,fun h x hx hy he => ?_⟩
  change fixExtra A B h (f x) = f (V h x)
  unfold f
  rw [dif_pos hx, dif_pos hy]
  exact congrArg Sum.inl (hA h x hx hy he)

variable [Fintype X] [Nonempty X]

theorem repair (ht : 0 < t) (hu : t < 1/8) :
    ∃ (Y : Type) (_ : Fintype Y) (e : X ↪ Y) (W : F →* Equiv.Perm Y),
      1 ≤ (Fintype.card Y : ℝ) / Fintype.card X ∧
      (Fintype.card Y : ℝ) / Fintype.card X ≤ (1-t)⁻¹ + eps V / t^2 ∧
      ∀ h x, Good V t x → Good V t (V h x) → err V x h ≤ t → W h (e x) = e (V h x) := by
  letI := Fintype.ofFinite (Classes V t ht hu)
  obtain ⟨e,W,he⟩ := adjoin V t (goodClass V t ht hu) (goodClass_injective V t ht hu)
    (action V t ht hu) (goodClass_shift V t ht hu)
  have hx : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine ⟨_,inferInstance,e,W,?_,?_,he⟩
  · rw [one_le_div hx]
    exact_mod_cast Fintype.card_le_of_injective e e.injective
  · rw [div_le_iff₀ hx, add_mul, Fintype.card_sum, Nat.cast_add]
    apply add_le_add _ (bad_count V t ht)
    rw [← div_eq_inv_mul, le_div_iff₀ (by linarith : 0 < 1 - t), mul_comm]
    exact classes_card V t ht hu

theorem finite_pointwise (ht : 0 < t) (hu : t < 1/8) :
    ∃ (Y : Type) (_ : Fintype Y) (e : X ↪ Y) (W : F →* Equiv.Perm Y),
      1 ≤ (Fintype.card Y : ℝ) / Fintype.card X ∧
      (Fintype.card Y : ℝ) / Fintype.card X ≤ (1-t)⁻¹ + eps V / t^2 ∧
      ∀ h, (𝔼 x, fail (W h (e x)) (e (V h x))) ≤ 2 * eps V / t^2 + defect V h / t := by
  obtain ⟨Y,fY,e,W,hl,hr,he⟩ := repair V t ht hu
  exact ⟨Y,fY,e,W,hl,hr,column_error V t e W he ht⟩

/-- The same enlargement and action give the bound simultaneously for
all probability laws on F. -/
theorem finite (ht : 0 < t) (hu : t < 1/8) :
    ∃ (Y : Type) (_ : Fintype Y) (e : X ↪ Y) (W : F →* Equiv.Perm Y),
      1 ≤ (Fintype.card Y : ℝ) / Fintype.card X ∧
      (Fintype.card Y : ℝ) / Fintype.card X ≤ (1-t)⁻¹ + eps V / t^2 ∧
      ∀ ν : F → ℝ, (∀ h, 0 ≤ ν h) → (∑ h, ν h = 1) →
        (∑ h, ν h * (𝔼 x, fail (W h (e x)) (e (V h x)))) ≤
          2 * eps V / t^2 + (∑ h, ν h * defect V h) / t := by
  obtain ⟨Y,fY,e,W,hl,hr,he⟩ := repair V t ht hu
  exact ⟨Y,fY,e,W,hl,hr,law_error V t ht e W he⟩

end LinearTest.Stability
