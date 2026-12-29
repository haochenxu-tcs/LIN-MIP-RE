import LinearTest.RepairFlags
import Mathlib.Tactic.LinearCombination

/-! # Mixing of oriented panels and the two disagreement moments (P §4)

The link assumption is an upper spectral estimate only. Subtracting
the bipartite sign component before polarization gives the mixed estimate
without requiring a lower spectral gap.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset
open scoped Classical BigOperators
variable {F V E T : Type} [Fintype F] (G : Flags F V E T)
variable {β ℓ : ℝ}

def Upper (β : ℝ) : Prop :=
  ∀ v f, G.Panel f →
    G.avg v (fun i => f i * f (G.flip i)) ≤
    β * G.avg v (fun i => (f i)^2) + (1-β) * (G.avg v f)^2

def Walk (ℓ : ℝ) : Prop :=
  ∀ f : V → ℝ, (𝔼 i, f (G.base i) * f (G.head i)) ≤
    (𝔼 i, f (G.base i))^2 + ℓ * (𝔼 i, (f (G.base i))^2)

theorem sign_bound (h : G.Upper β) (hb : 0 ≤ β) (v : V) (f : F → ℝ) (hf : G.Panel f) :
    G.avg v (fun i => f i * f (G.flip i)) ≤ β * G.avg v (fun i => (f i)^2) +
      (G.avg v f)^2 - (G.avg v (fun i => G.side i * f i))^2 := by
  let a := G.avg v (fun i => G.side i * f i)
  let g := fun i => f i - a * G.side i
  have hg : G.Panel g := by
    intro i j he
    unfold g
    rw [hf he,G.side_edge he]
  have hg₀ : G.avg v g = G.avg v f := by
    have hz := G.avg_zero v
    simp only [g,avg,expect_sub_distrib,← mul_expect] at hz ⊢
    rw [hz,mul_zero,sub_zero]
  have hg₁ : G.avg v (fun i => (g i)^2) = G.avg v (fun i => (f i)^2) - a^2 := by
    have he (i : F) : (g i)^2 = (f i)^2 - 2*a * (G.side i * f i) + a^2 := by
      unfold g
      rw [sub_sq,mul_pow,G.side_sq]
      ring
    have ha : (𝔼 i ∈ G.star v, G.side i * f i) = a := rfl
    simp only [avg,he,expect_add_distrib,expect_sub_distrib,← mul_expect,
      expect_const (G.star_pos v),ha]
    ring
  have hg₂ : G.avg v (fun i => g i * g (G.flip i)) =
      G.avg v (fun i => f i * f (G.flip i)) + a^2 := by
    have he (i : F) : g i * g (G.flip i) =
        f i * f (G.flip i) + a * (G.side i * f i) +
          a * (G.side (G.flip i) * f (G.flip i)) - a^2 := by
      unfold g
      rw [G.side_flip]
      linear_combination -a^2 * G.side_sq i
    have ha : (𝔼 i ∈ G.star v, G.side i * f i) = a := rfl
    have ha' : (𝔼 i ∈ G.star v, G.side (G.flip i) * f (G.flip i)) = a :=
      G.avg_flip v (fun i => G.side i * f i)
    simp only [avg,he,expect_add_distrib,expect_sub_distrib,← mul_expect,
      expect_const (G.star_pos v),ha,ha']
    ring
  have hh := h v g hg
  rw [hg₀,hg₁,hg₂] at hh
  change _ ≤ _ + _ - a^2
  linarith only [hh,mul_nonneg hb (sq_nonneg a),mul_nonneg hb (sq_nonneg (G.avg v f))]

theorem signed_mean (v : V) (f : F → ℝ) (hf : ∀ i, 0 ≤ f i) :
    |G.avg v (fun i => G.side i * f i)| ≤ G.avg v f := by
  apply abs_le.mpr
  constructor
  · unfold avg
    rw [← expect_neg_distrib]
    apply expect_le_expect
    intro i _
    have hi := sq_eq_one_iff.mp (G.side_sq i)
    rcases hi with hi|hi <;> rw [hi] <;> linarith [hf i]
  · apply expect_le_expect
    intro i _
    have hi := sq_eq_one_iff.mp (G.side_sq i)
    rcases hi with hi|hi <;> rw [hi] <;> linarith [hf i]

theorem cross (h : G.Upper β) (hb : 0 ≤ β) (v : V) (f g : F → ℝ)
    (hf : G.Panel f) (hg : G.Panel g) (hf' : ∀ i, 0 ≤ f i) (hg' : ∀ i, 0 ≤ g i) :
    G.avg v (fun i => f i * g (G.flip i)) ≤
      2 * (G.avg v f * G.avg v g) +
        (β/2) * (G.avg v (fun i => (f i)^2) + G.avg v (fun i => (g i)^2)) := by
  let u := fun i => f i + g i
  let t := fun i => G.side i * (f i - g i)
  have hu : G.Panel u := by
    intro i j he
    unfold u
    rw [hf he,hg he]
  have ht : G.Panel t := by
    intro i j he
    unfold t
    rw [hf he,hg he,G.side_edge he]
  have hi := add_le_add (G.sign_bound h hb v u hu) (G.sign_bound h hb v t ht)
  have hc : G.avg v (fun i => u i * u (G.flip i)) + G.avg v (fun i => t i * t (G.flip i)) =
      4 * G.avg v (fun i => f i * g (G.flip i)) := by
    have hfg : G.avg v (fun i => f (G.flip i) * g i) = G.avg v (fun i => f i * g (G.flip i)) := by
      simpa only [flip_flip] using G.avg_flip v (fun i => f i * g (G.flip i))
    rw [show 4 * G.avg v (fun i => f i * g (G.flip i)) =
      2 * G.avg v (fun i => f i * g (G.flip i)) + 2 * G.avg v (fun i => f (G.flip i) * g i) by rw [hfg];ring]
    unfold avg
    rw [← expect_add_distrib,mul_expect,mul_expect,← expect_add_distrib]
    apply expect_congr rfl
    intro i _
    unfold u t
    rw [G.side_flip]
    linear_combination -(f i - g i)*(f (G.flip i) - g (G.flip i)) * G.side_sq i
  have hs : G.avg v (fun i => (u i)^2) + G.avg v (fun i => (t i)^2) =
      2 * (G.avg v (fun i => (f i)^2) + G.avg v (fun i => (g i)^2)) := by
    unfold avg
    rw [← expect_add_distrib,← expect_add_distrib,mul_expect]
    apply expect_congr rfl
    intro i _
    unfold t u
    rw [mul_pow,G.side_sq]
    ring
  have ht' : (fun i => G.side i * t i) = fun i => f i - g i := by
    ext i
    simp only [t,← mul_assoc,← pow_two,G.side_sq,one_mul]
  have hneg := (neg_le_abs _).trans ((abs_mul _ _).le.trans
    (mul_le_mul (G.signed_mean v f hf') (G.signed_mean v g hg') (abs_nonneg _) (expect_nonneg (fun i _ => hf' i))))
  rw [hc,ht'] at hi
  have hsq := congrArg (fun x : ℝ => β * x) hs
  simp only [avg,u,t,mul_add,mul_sub,expect_add_distrib,expect_sub_distrib] at hi hneg hsq ⊢
  linarith only [hi,hsq,hneg]

end LinearTest.Repair.Flags
