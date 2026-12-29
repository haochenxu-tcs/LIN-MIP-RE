import Advance.AcrossBasic

/-! Comparing the two normalized measures of a matched pair.
Intertwining claims can be pulled in either direction even when the
ambient mass of both components tends to zero. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery Finset
open scoped Classical Topology

section Finite
variable {X Y Z : Type} [Fintype X] [Fintype Y] (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z)

def hits : Set X := {x | U (e x) ∈ Set.range f}

theorem count_le (A : Set X) (B : Set Y) (h : ∀ x ∈ A, ∃ y ∈ B, U (e x) = f y) :
    (points A).card ≤ (points B).card := by
  rw [← card_image_of_injective _ (U.injective.comp e.injective),
    ← card_image_of_injective (points B) f.injective]
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,e'⟩ := h x (mem_points.mp hx)
  exact mem_image.mpr ⟨y,mem_points.mpr hy,e'.symm⟩

theorem count_hits : (points (hits e f U)).card ≤ (points (hits f e U⁻¹)).card := by
  apply count_le e f U
  rintro x ⟨y,hy⟩
  exact ⟨y,⟨x,by rw [hy,Perm.inv_apply_self]⟩,hy.symm⟩

variable [Nonempty X] [Nonempty Y]

theorem balance :
    density (hits e f U) * Fintype.card X = density (hits f e U⁻¹) * Fintype.card Y := by
  have hc : (points (hits e f U)).card = (points (hits f e U⁻¹)).card :=
    le_antisymm (count_hits e f U) (by simpa only [inv_inv] using count_hits f e U⁻¹)
  rw [density,density,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity),hc]

theorem pull_bound (A : Set X) (B : Set Y)
    (h : ∀ x ∈ A, ∃ y ∈ B, U (e x) = f y) :
    density A ≤ (Fintype.card Y : ℝ) / Fintype.card X * density B := by
  rw [density,density,div_mul_div_comm,mul_comm (Fintype.card X : ℝ),mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_le e f U A B h)) (by positivity)

end Finite

variable {X Y Z : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}

theorem Link.full (h : Link e f U) :
    Tendsto (fun i => density (hits (e i) (f i) (U i))) atTop (𝓝 1) := by
  have ht : Tendsto (fun i => density (hits (e i) (f i) (U i))ᶜ) atTop (𝓝 0) := h.forward
  have hs := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  simpa only [density_compl,sub_sub_cancel,sub_zero] using hs

theorem Link.ratio (h : Link e f U) :
    Tendsto (fun i => (Fintype.card (X i) : ℝ) / Fintype.card (Y i)) atTop (𝓝 1) := by
  have he := h.symm.full.div h.full one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [h.full.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with i hi
  apply (div_eq_div_iff (ne_of_gt hi) (by positivity : (Fintype.card (Y i):ℝ) ≠ 0)).mpr
  rw [mul_comm (Fintype.card (X i):ℝ)]
  exact (balance (e i) (f i) (U i)).symm

theorem Link.pull (h : Link e f U) {P : ∀ i, Y i → Prop} (hp : Typical P) :
    Typical (fun i x => ∃ y, U i (e i x) = f i y ∧ P i y) := by
  let B := fun i => {y | ¬P i y}
  let A := fun i => {x | ∃ y ∈ B i, U i (e i x) = f i y}
  have hb := h.symm.ratio.mul (show Tendsto (fun i => density (B i)) atTop (𝓝 0) from hp)
  rw [mul_zero] at hb
  have ha : Tendsto (fun i => density (A i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => density_nonneg _)
      (fun i => pull_bound (e i) (f i) (U i) (A i) (B i) (fun _ hx => hx)) hb
  have he := h.forward.add ha
  rw [add_zero] at he
  refine squeeze_zero (fun _ => density_nonneg _) ?_ he
  intro i
  apply density_union_bound
  intro x hx
  by_cases hm : U i (e i x) ∈ Set.range (f i)
  · obtain ⟨y,hy⟩ := hm
    exact Or.inr ⟨y,fun hp' => hx ⟨y,hy.symm,hp'⟩,hy.symm⟩
  · exact Or.inl hm

end LinearTest.Path
