import LinearTest.BitGame

/-! # The honest signs and their translation under the chart action -/
noncomputable section
namespace LinearTest.Hon
open BitGame SemidirectProduct
open scoped Classical

section
variable {G X I : Type} [Group G] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] (ρ : G →* Equiv.Perm X) (b : I → X → Bool)

def bit (j : I) : Tags G I := inl (Tag.Bits.originalMark (ZMod 2) G Three j)

theorem bit_eq (j : I) : bit (G := G) j = Tag.Bits.originalPort (ZMod 2) 1 j := by
  rw [Tag.Bits.originalPort,map_one,one_mul,inv_one,map_one,mul_one]
  rfl

theorem visible (j : I) (v : Space p ρ I) (a : Three) (t : Two) (x : Base ρ I) :
    (act p ρ b (bit j)).val v a t x = Character.sign (K p) (b j x.1) * v a t x := by
  rw [bit_eq]
  change Tag.Bits.realize (ZMod 2) (K p) ρ b (Tag.Bits.originalPort (D := Three) (ZMod 2) 1 j)
    (v a t) x = _
  rw [Tag.Bits.realize_translated,inv_one,map_one]
  rfl

theorem square (j : I) : act p ρ b (bit j) * act p ρ b (bit j) = 1 := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  funext a t x
  change (act p ρ b (bit j)).val ((act p ρ b (bit j)).val v) a t x = v a t x
  rw [visible,visible]
  cases b j x.1 <;> simp [Character.sign]

theorem diagonal (j l : I) : Commute (act p ρ b (bit j)) (act p ρ b (bit l)) := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  funext a t x
  change (act p ρ b (bit j)).val ((act p ρ b (bit l)).val v) a t x =
    (act p ρ b (bit l)).val ((act p ρ b (bit j)).val v) a t x
  rw [visible,visible,visible,visible,mul_left_comm]

theorem conjugate (g : G) (j : I) (he : ∀ x, b j (ρ g⁻¹ x) = b j x) :
    Commute (act p ρ b (inr g)) (act p ρ b (bit j)) := by
  change _ * _ = _ * _
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← map_inv,← map_inv,← map_mul,← map_mul]
  apply Units.ext
  apply LinearMap.ext
  intro v
  funext a t x
  change Tag.Bits.realize (ZMod 2) (K p) ρ b (Tag.Bits.originalPort (D := Three) (ZMod 2) g j)
    (v a t) x = (act p ρ b (bit j)).val v a t x
  rw [Tag.Bits.realize_translated,visible,he]

end

end LinearTest.Hon
