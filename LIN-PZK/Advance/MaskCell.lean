import LinearTest.BitDecode
import LinearTest.ExpanderMass
/-! Compare a repaired patch with the old field and old approximate
shifts. No joint full-measure set over the shift labels is assumed. -/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv ExpanderMass Finset Filter
open scoped BigOperators Classical Topology
set_option maxHeartbeats 400000
variable {X Y B Ω : Type} [Fintype X] [Fintype Y] [CommGroup B] {p : ℕ} [Fact p.Prime]
    {ε δ : ℝ}

structure Models (P : Patch Ω B p) (j : Fin P.size → X) (f : X → ZMod p)
    (V : B → Perm X) (δ ε : ℝ) : Prop where
  size : 0 < P.size
  dist : δ*P.size ≤ P.d
  inv : Invariant (pull _ P.τ) P.code
  min : Minimum P.code P.d
  mem : P.g ∈ P.code
  lower : ∀ U, density U ≤ density (j ⁻¹' U) + ε
  upper : ∀ U, density (j ⁻¹' U) ≤ density U + ε
  color : (ham (f ∘ j) P.g : ℝ) / P.size ≤ ε
  shift : ∀ a, (ham (V a ∘ j) (j ∘ P.τ a) : ℝ) / P.size ≤ ε

theorem fraction_eq {Z : Type} {m : ℕ} (u v : Fin m → Z) :
    (ham u v:ℝ) / m = density {i | u i ≠ v i} := by
  rw [density,Fintype.card_fin]
  congr 2
  apply congrArg Finset.card
  ext i
  simp [ham]

variable {P : Patch Ω B p} {j : Fin P.size → X} {f : X → ZMod p}
    {V : B → Perm X} {g : Y → ZMod p} {W : B → Perm Y} (h : Models P j f V δ ε)

include h in
theorem Models.shift_transfer (u : X → Y) {a : B} {t : ℝ}
    (hs : density {x | W a (u x) ≠ u (V a x)} ≤ t) :
    (ham (W a ∘ (u ∘ j)) ((u ∘ j) ∘ P.τ a) : ℝ) / P.size ≤ t + ε + ε := by
  have hr := (h.upper {x | W a (u x) ≠ u (V a x)}).trans (add_le_add hs (le_refl ε))
  have hh := h.shift a
  rw [fraction_eq] at hh ⊢
  refine le_trans ?_ (add_le_add hr hh)
  apply density_union_bound
  intro i hi
  refine or_iff_not_imp_left.mpr fun he hb => hi ?_
  exact (not_not.mp he).trans (congrArg u hb)

include h in
theorem Models.color_transfer (u : X → Y) {t : ℝ}
    (hs : density {x | g (u x) ≠ f x} ≤ t) :
    (ham (g ∘ (u ∘ j)) P.g : ℝ) / P.size ≤ t + ε + ε := by
  have hr := (h.upper {x | g (u x) ≠ f x}).trans (add_le_add hs (le_refl ε))
  have hh := h.color
  rw [fraction_eq] at hh ⊢
  refine le_trans ?_ (add_le_add hr hh)
  apply density_union_bound
  intro i hi
  refine or_iff_not_imp_left.mpr fun he hb => hi ?_
  exact (not_not.mp he).trans hb

end LinearTest.BitGame
