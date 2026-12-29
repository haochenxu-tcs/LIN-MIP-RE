import LinearTest.StarPuncture
import LinearTest.RepairTransfer

/-! # Simultaneous choices for pruning and punctured agreement -/
noncomputable section
namespace LinearTest.Repair.Flags.Chart
open Filter Star

theorem parameters (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ η : ℝ, 0 < γ ∧ γ < δ ∧ 0 < η ∧ η < δ ∧ η < 1/2 ∧ 0 ≤ beta γ η ∧
      beta γ η < 1/16 ∧ 2*(beta γ η/(1-beta γ η)) + beta γ η < tol/256 ∧
      ∃ N : ℕ, ∀ p : ℕ, N < p → 1/(p:ℝ) ≤ γ^2 := by
  obtain ⟨η,he,he'⟩ := exists_between (lt_min hδ
    (show (0:ℝ) < tol / 10^5 by norm_num [tol]))
  obtain ⟨hd,ht⟩ := lt_min_iff.mp he'
  obtain ⟨γ,hg,hg'⟩ := exists_between he
  have he₀ : η < 1/1000 := ht.trans (by norm_num [tol])
  obtain ⟨hb,hb'⟩ := Pruning.beta_small he he₀ ht hg.le hg'
  obtain ⟨N,hN⟩ := exists_nat_gt (1/γ^2)
  refine ⟨γ,η,hg,hg'.trans hd,he,hd,by linarith only [he₀],?_,hb,hb',N,?_⟩
  · unfold beta
    exact div_nonneg (by positivity) (by linarith only [he₀])
  · intro p hp
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hp' : (N:ℝ) < p := by exact_mod_cast hp
    apply (div_le_iff₀ hp₀).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < γ^2)).mp (hN.trans hp')).le

/-- These choices also meet the original pruning inequalities H4.
The lower bound on p is independent of the invariant mass parameter q. -/
theorem eventual (m : ℕ) :
    ∃ v η : ℝ, 0 < η ∧ 0 < v ∧ v + η < tol ∧
      ∀ᶠ p : ℕ in atTop, Pruning.Feasible m tol v η p ∧ 12 < p ∧
        0 < 1/Real.sqrt p ∧ 1/(p:ℝ) ≤ (1/Real.sqrt p)^2 ∧
        0 ≤ beta (1/Real.sqrt p) η := by
  obtain ⟨v,η,he,he',hv,hv',hs,h⟩ := Pruning.choose_parameters m
    (show 0 < tol by norm_num [tol])
  refine ⟨v,η,he,hv,?_,?_⟩
  · unfold tol at he' ⊢
    linarith only [hv',he']
  filter_upwards [h,eventually_gt_atTop 12] with p hp hp'
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  refine ⟨hp,hp',by positivity,?_,?_⟩
  · rw [div_pow,one_pow,Real.sq_sqrt hp₀.le]
  · exact div_nonneg (by positivity) (by linarith only [hv,hs])

end LinearTest.Repair.Flags.Chart
