import LinearTest.SmoothLevel

/-! # An almost-invariant vector with bounded norm gives a smoothed set. -/
noncomputable section
namespace LinearTest.Smooth
open ExpanderMass Decomp Equiv Finset
open scoped Classical symmDiff

theorem rounded (I : Type) [Fintype I] (α : ℝ) (hα : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (X : Type) [Fintype X] (σ : I → Perm X) (s : Set X) (f : Vec X),
      ‖f‖^2 ≤ 4 * mass s →
      (∑ i, ‖move (σ i) f - f‖^2) ≤ 2 * ε * mass s →
      ∃ U : Set X, mass (U ∆ s) ≤ 16 * ‖f - mark s‖^2 ∧ cost σ U ≤ α * (mass s / 2) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (256 * Fintype.card I / α)
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  let w := 1 / (2 * (m:ℝ))
  have hw : 0 < w := by unfold w; positivity
  have hmw : m * w = 1/2 := by unfold w; field_simp; ring
  refine ⟨α * w^2 / 8,by positivity,?_⟩
  intro X _ σ s f hsq he
  obtain ⟨t,ht,ht',ht''⟩ := light_band f m hm' w hw hmw
  refine ⟨level f t,level_dist f s ht ht',?_⟩
  have hb : Fintype.card I * mass (band f t w) ≤ α * mass s / 4 := by
    have h₁ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hα).mp hm).le (mass_nonneg (band f t w))
    have h₂ := mul_le_mul_of_nonneg_right (show m * mass (band f t w) ≤ 64 * mass s by
      linarith only [ht'',hsq]) hα.le
    linarith only [h₁,h₂]
  have hc := sum_le_sum (s := univ) (fun i _ => edge_level f (σ i) t hw)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_div] at hc
  have hd := div_le_div_of_nonneg_right he (sq_nonneg w)
  have hd' : 2 * (α * w^2 / 8) * mass s / w^2 = α * mass s / 4 := by
    field_simp
    ring
  rw [hd'] at hd
  unfold cost
  linarith only [hb,hc,hd]

end LinearTest.Smooth
