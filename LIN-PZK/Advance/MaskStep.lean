import Advance.MaskCell
import Advance.TransProfile
/-! One-way profile comparison. A map between the two *old* cells
suffices. No map between repaired code coordinates is needed. -/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv ExpanderMass Finset Filter
open scoped BigOperators Classical Topology
set_option maxHeartbeats 400000
variable {X Y B Ω : Type} [Fintype X] [Fintype Y] [CommGroup B] {p : ℕ} [Fact p.Prime]
    {ε δ : ℝ}

variable {P Q : Patch Ω B p} {j : Fin P.size → X} {i : Fin Q.size → Y}
    {f : X → ZMod p} {V : B → Perm X} {g : Y → ZMod p} {W : B → Perm Y}
    (hP : Models P j f V δ ε) (hQ : Models Q i g W δ ε)

def maskCost (k : ℕ) (s t : ℝ) :=
  t + 2 * ((2:ℝ)^k * (s+s) + s) + s + (2:ℝ)^k * ((t+s+s) + (t+s+s))

theorem maskCost_zero (k : ℕ) {s t : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun i => maskCost k (s i) (t i)) atTop (𝓝 0) := by
  have hb := (ht.add hs).add hs
  simpa only [maskCost,zero_add,mul_zero] using
    ((ht.add ((((hs.add hs).const_mul ((2:ℝ)^k)).add hs).const_mul 2)).add hs).add
    ((hb.add hb).const_mul ((2:ℝ)^k))

include hP hQ in
theorem Models.agree {k : ℕ} {t : ℝ} (u : X → Y)
    (hb : ∀ A, density (u ⁻¹' A) ≤ t + 2 * density A)
    (hc : density {x | g (u x) ≠ f x} ≤ t)
    (hv : ∀ a, density {x | W a (u x) ≠ u (V a x)} ≤ t)
    (hd : maskCost k ε t < δ)
    (w : List (B × Bool)) (hw : sig k Q w) : sig k P w := by
  have h₁ := zero_mask Q i g W w hQ.color hQ.shift hQ.lower hw
  have h₂ := (hP.upper (u ⁻¹' {y | checkMask g W w y ≠ 0})).trans
    (add_le_add ((hb _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)))) le_rfl)
  exact small_mask P (u ∘ j) g W w hw.1 (hP.color_transfer u hc)
    (fun a => hP.shift_transfer u (hv a)) hP.size hP.dist hP.inv hP.min hP.mem h₂ hd

end LinearTest.BitGame
