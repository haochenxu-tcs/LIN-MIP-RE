import LinearTest.RepairSymmetry

/-!
# Density and approximation on the retained component family

Both tests in the approximation hypothesis are now measured on
the original, unpruned corner system.
-/
noncomputable section
namespace LinearTest.Repair.Selection
open Finset Star Flags Flags.Chart Pruning Filter
open scoped BigOperators Classical Topology

variable {m p M q : ℕ} [Fact p.Prime] {δ η : ℝ} {I : ℕ → Type} [∀ n, Fintype (I n)]
    (A : ℕ → Source p) (C : ∀ n, I n → Component p M δ η) (S : ∀ n, Selection (A n) (C n))

theorem original_correction (hp : Sufficient m p δ η) (hq : 0 < q)
    (X : ∀ n, (A n).Input)
    (hg : Tendsto (fun n => (A n).glueRate (X n)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (A n).panelRate (X n)) atTop (𝓝 0)) :
    ∃ g : ∀ n i, (big (C n) (A n) q i).T → ZMod p,
      (∀ n, g n ∈ Component.unionCode (big (C n) (A n) q)) ∧
      Tendsto (fun n => Component.loss (big (C n) (A n) q)
        (fraction (A n) (big (C n) (A n) q)) (((S n).keep q).restrict (X n)) (g n)) atTop (𝓝 0) := by
  apply Component.asymptotic _ _ hp (show 0 < (q:ℝ) by exact_mod_cast hq) (fun n i => i.property)
  have hu := (hg.const_mul (2:ℝ)).add (ht.const_mul (8*(M:ℝ)))
  rw [mul_zero,mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_
    (fun n => ((S n).keep q).test_bound (X n))
  intro n
  exact sum_nonneg fun _ _ => mul_nonneg (by unfold fraction;positivity) (Component.err_nn _ _)

theorem full_density (hp : Sufficient m p δ η) (hq : 0 < q)
    (hm : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      Nonempty (Corners.MomentModel (fun n => (A n).H) U q (1/Real.sqrt p)))
    (B : ∀ n, Set (A n).V) (R : ∀ n, Set (A n).E)
    (hloss : Tendsto (fun n => (A n).H.loss (B n) (R n)) atTop (𝓝 0))
    (hd : ∀ n, (S n).Complete (B n) (R n)) :
    Tendsto (fun n => ∑ i, fraction (A n) (big (C n) (A n) q) i) atTop (𝓝 1) := by
  obtain ⟨he,_,ht,hf,_,hg,_⟩ := hp
  have hl : (1/Real.sqrt p)/(1-1/Real.sqrt p) ≤ 1/8 := by
    have hv := hf.2.1.vertex_loss
    unfold tol at ht
    linarith only [ht,hv,he]
  obtain ⟨ε,_,hε,hw⟩ := Corners.uniform_h1 (fun n => (A n).H) hq hg hf.1 hm
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hu := (hε.add hloss).const_mul (8:ℝ)
  simp only [add_zero,mul_zero] at hu
  have hsmall := (hu.add hloss).const_mul (q:ℝ)
  simp only [add_zero,mul_zero] at hsmall
  have ho : Tendsto (fun n => ((S n).keep q).omitted) atTop (𝓝 0) := by
    have hub := hloss.add hu
    rw [add_zero] at hub
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    · exact Eventually.of_forall fun _ => expect_nonneg fun _ _ => (ind_mem _).1
    filter_upwards [hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n hn
    exact (hd n).omitted_le hq' hl (hw n) (le_of_lt hn)
  have hl' := ho.const_sub (1:ℝ)
  rw [sub_zero] at hl'
  exact hl'.congr' (Eventually.of_forall fun n => ((S n).keep q).selected_mass.symm)

end LinearTest.Repair.Selection
