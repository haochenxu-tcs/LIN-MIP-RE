import Recovery.MassPre
import LinearTest.StarLimit

/-!
# A finite variational substitute for the limiting spectral theorem

Choose a test maximizing the violation on the compact cube. Moving
toward its neighbor average is feasible, so its directional derivative
cannot be positive. Perturb this maximizer once in the pre-gap
inequality to show that the shifted test has tiny edge energy.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical

variable {F V E : Type} [Fintype F] [Fintype V] (G : Corners F V E)

theorem pair_expand (a : ℝ) (f g : V → ℝ) : G.pair (f+a • g) (f+a • g) =
    G.pair f f + 2*a * G.pair g f + a^2 * G.pair g g := by
  rw [← G.dot_walk,G.walk_add,G.walk_scale,G.dot_add,G.dot_add_r,G.dot_scale_r,G.dot_scale,
    G.dot_add_r,G.dot_scale_r,G.dot_walk,G.dot_walk,G.dot_walk,G.dot_walk,G.pair_symm f g]
  ring

omit [Fintype V] in
theorem second_expand (a : ℝ) (f g : V → ℝ) : G.second (f+a • g) =
    G.second f + 2*a * G.dot g f + a^2 * G.second g := by
  rw [← G.dot_self,G.dot_add,G.dot_add_r,G.dot_scale_r,G.dot_scale,G.dot_add_r,G.dot_scale_r,
    G.dot_self,G.dot_self,G.dot_sym f g]
  ring

omit [Fintype V] in
theorem mean_move (a : ℝ) (f g : V → ℝ) :
    G.mean (f+a • (g-f)) = G.mean f + a * (G.mean g-G.mean f) := by
  simp only [mean,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    expect_add_distrib,← mul_expect,expect_sub_distrib]

theorem defect_variation (q l a : ℝ) (f : V → ℝ) :
    G.defect q l (f+a • (G.walk f-f)) = G.defect q l f + 2*a * G.quad l f +
      a^2 * (G.pair (G.walk f-f) (G.walk f-f) - l * G.second (G.walk f-f)) := by
  rw [defect,defect,G.mean_move,G.walk_mean,G.pair_expand,G.second_expand,quad,shift,
    G.dot_minus_r,G.dot_scale_r,G.dot_walk]
  ring

omit [Fintype F] [Fintype V] in
private theorem derivative_left (c d : ℝ) (h : ∀ a : ℝ, 0 < a → a ≤ 1 →
    2*a*c + a^2*d ≤ 0) : c ≤ 0 := by
  by_contra! hc
  let a := min 1 (c/(1+|d|))
  have ha : 0 < a := by unfold a;positivity
  have h₁ : a * (1+|d|) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₂ := mul_le_mul_of_nonneg_left (neg_abs_le d) ha.le
  have h₃ : 0 < 2*c + a*d := by linarith only [ha,hc,h₁,h₂]
  linarith only [h a ha (min_le_left _ _),mul_pos ha h₃]

theorem first_variation (q l : ℝ) {f : V → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 2)
    (ho : G.ApproxH1 q l (G.defect q l f)) : G.quad l f ≤ 0 := by
  apply derivative_left _ (G.pair (G.walk f-f) (G.walk f-f) - l * G.second (G.walk f-f))
  intro a ha ha'
  let g := f+a • (G.walk f-f)
  have hbox (x : V) : g x ∈ Set.Icc (0:ℝ) 2 := by
    obtain ⟨h₁,h₂⟩ := hf x
    obtain ⟨h₃,h₄⟩ := G.walk_box hf x
    have h₅ := sub_nonneg.mpr ha'
    simp only [g,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Set.mem_Icc]
    constructor
    · linarith only [mul_nonneg h₅ h₁,mul_nonneg ha.le h₃]
    · linarith only [mul_le_mul_of_nonneg_left h₂ h₅,mul_le_mul_of_nonneg_left h₄ ha.le]
  have h : G.defect q l g ≤ G.defect q l f := sub_le_iff_le_add'.mpr (ho g hbox)
  rw [show g = f+a • (G.walk f-f) by rfl,G.defect_variation] at h
  linarith only [h]

omit [Fintype V] in
theorem shifted_box {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    {f : V → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 2) (x : V) :
    (f + (1/2:ℝ) • G.shift l f) x ∈ Set.Icc (0:ℝ) 3 := by
  obtain ⟨h₁,h₂⟩ := hf x
  obtain ⟨h₃,h₄⟩ := G.walk_box hf x
  simp only [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Set.mem_Icc]
  constructor
  · linarith only [h₁,h₃,mul_le_of_le_one_left h₁ hl']
  · linarith only [h₂,h₄,mul_nonneg hl h₁]

theorem shifted_dissipation {p : ℕ} [Fact p.Prime] {γ : ℝ}
    (hg : 0 < γ) (hg' : γ < 1/2) (hp : 1/(p:ℝ) ≤ γ^2)
    (hc : ∀ x, ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U),
      Nonempty (G.Original x p U))
    {q : ℝ} {f : V → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 2)
    (ho : G.ApproxH1 q (γ/(1-γ)) (G.defect q (γ/(1-γ)) f)) :
    G.diss (G.shift (γ/(1-γ)) f) ≤ 36*G.error := by
  have h₀ : 0 < 1-γ := by linarith
  have h₁ : γ/(1-γ) ≤ 1 := (div_le_one h₀).mpr (by linarith)
  have hq := G.first_variation _ _ hf ho
  have hd := G.quad_descent h₁ f
  have hb := G.shifted_box (div_nonneg hg.le h₀.le) h₁ hf
  have hw := G.original_pre hg hg' hp hc hb
  linarith only [hw,hq,hd]

end LinearTest.Pruning.Corners
