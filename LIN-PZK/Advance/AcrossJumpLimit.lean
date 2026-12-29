import Advance.AcrossJump

/-! # Asymptotic transport of translates, colors and normalized weights -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass
open scoped Classical Topology

variable {X Y Z : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}
    {p : ∀ i, Perm (X i)} {q : ∀ i, Perm (Y i)}

abbrev jumps (e : ∀ i, X i ↪ Z i) (f : ∀ i, Y i ↪ Z i) (U : ∀ i, Perm (Z i)) :=
  fun i => jump (e i) (f i) (U i)

theorem Link.jump_pull (h : Link e f U) {S : ∀ i, Set (Y i)}
    (hs : Tendsto (fun i => density (S i)) atTop (𝓝 0)) :
    Tendsto (fun i => density (jumps e f U i ⁻¹' S i)) atTop (𝓝 0) := by
  have hu := h.forward.add (h.symm.ratio.mul hs)
  rw [mul_zero,add_zero] at hu
  exact squeeze_zero (fun _ => density_nonneg _) (fun _ => Path.jump_pull _ _ _ _) hu

theorem Square.jump_metric (hs : Square e f U p q) :
    Tendsto (fun i => density {x | q i (jumps e f U i x) ≠ jumps e f U i (p i x)})
      atTop (𝓝 0) :=
  squeeze_zero (fun _ => density_nonneg _) (fun _ => Path.jump_metric _ _ _ _ _) hs.comm

theorem Link.jump_color (h : Link e f U) {H : ℕ → Type} (r : ∀ i, Z i → H i)
    (hr : Tendsto (fun i => density {x | r i (U i (e i x)) ≠ r i (e i x)}) atTop (𝓝 0)) :
    Tendsto (fun i => density {x | r i (f i (jumps e f U i x)) ≠ r i (e i x)})
      atTop (𝓝 0) := by
  have hu := h.forward.add hr
  rw [add_zero] at hu
  exact squeeze_zero (fun _ => density_nonneg _) (fun _ => Path.jump_color _ _ _ _) hu

theorem Link.jump_inverse (h : Link e f U) :
    Typical (fun i x => jumps f e (fun i => (U i)⁻¹) i (jumps e f U i x) = x) :=
  h.matches.mono fun i _ he => jump_return _ _ _ he

private theorem jump_variation_aux {a b s t r q d : ℝ}
    (ha : 0 ≤ a) (hu : a ≤ 1) (hb : 0 ≤ b) (hv : b ≤ 1)
    (h₁ : a ≤ s + r*b) (h₂ : b ≤ t + q*a)
    (h₃ : s + |r-1| < d) (h₄ : t + |q-1| < d) : |a-b| < d := by
  have hx := mul_le_mul_of_nonneg_right (le_abs_self (r-1)) hb
  have hy := mul_le_mul_of_nonneg_right (le_abs_self (q-1)) ha
  have hz := mul_le_of_le_one_right (abs_nonneg (r-1)) hv
  have hw := mul_le_of_le_one_right (abs_nonneg (q-1)) hu
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem Link.jump_uniform (h : Link e f U) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ S : Set (Y i),
      |density (jumps e f U i ⁻¹' S) - density S| < d := by
  have hu := h.forward.add ((h.symm.ratio.sub_const 1).abs)
  have hv := h.reverse.add ((h.ratio.sub_const 1).abs)
  rw [sub_self,abs_zero,add_zero] at hu hv
  filter_upwards [hu.eventually_lt_const hd,hv.eventually_lt_const hd] with i hu hv S
  exact jump_variation_aux (density_nonneg _) (density_le_one _) (density_nonneg _)
    (density_le_one _) (Path.jump_pull _ _ _ S) (jump_reverse _ _ _ S) hu hv

end LinearTest.Path
