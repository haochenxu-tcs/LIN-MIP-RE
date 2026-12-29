import Advance.ControlFrame
import Advance.PathDirectCuts
import Advance.PathDirectPaths
import Advance.PathDirectQueries

/-! Finite chart and profile requirements on the original unframed
geometry. There is no varying-word assumption on the profile costs. -/
noncomputable section
set_option maxHeartbeats 320000
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Draw Draw.Plan ExpanderMass
open scoped BigOperators Classical Topology

variable {r k p : ℕ} {O : Type} [Fact p.Prime] [Fintype O] {P : ℕ → Plan r k O}
    {S : ∀ i, (P i).Points p} (G : ∀ i, Geometry (S i))
    (A : ∀ i, Connection (G i)) (V : O → Shape r)
    {δ C : ℝ} {F : Finset (Fin r → ℤ)} {l : Filter ℕ}

def profileWords (V : O → Shape r) (F : Finset (Fin r → ℤ)) : Finset (Test.W (Ground r)) :=
  F.image translate ∪ univ.image (fun x : O × Ground r => guardWord (V x.1) x.2)

theorem finite_direct_fits_list (hv : ∀ i, (G i).Valid δ C)
    (hF : ∀ i, (P i).Fixed F)
    (hRepair : Tendsto (fun i => (G i).repairError) l (𝓝 0))
    (hSum : Tendsto (fun i => querySum (G i) (A i)) l (𝓝 0))
    (hProfile : ∀ w ∈ profileWords V F, Tendsto (fun i => profileCost (G i) (A i) w) l (𝓝 0))
    (hLabelCuts : Tendsto (fun i => labelCuts (G i) (A i) V) l (𝓝 0))
    (hLaws : ∀ w ∈ Hon.Generate.Center.groundTests V,
      Tendsto (fun i => lawBudget (G i) (A i) w) l (𝓝 0)) :
    FiniteDirectFits P V S (fun i => extend (G i) (A i)) δ C l := by
  apply finite_direct_fits P V S G A hv hRepair (directAccess_limit G A hv hSum) _ _ hLaws
  · refine squeeze_zero (fun i => directPaths_nn _ _ (hv i))
      (fun i => directPaths_bound (G i) (A i) (hv i) (hF i)) ?_
    simpa only [sum_const_zero] using
      tendsto_finset_sum F (fun z hz => hProfile (translate z)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)))
  · have hf (t : Ground r) : Tendsto (fun i =>
        ∑ o, profileCost (G i) (A i) (guardWord (V o) t)) l (𝓝 0) := by
      simpa only [sum_const_zero] using tendsto_finset_sum univ (fun o _ =>
        hProfile (guardWord (V o) t) (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (o,t)))))
    refine squeeze_zero (fun i => directCuts_nn _ _ _ (hv i))
      (fun i => directCuts_bound_fixed (G i) (A i) V (hv i)) ?_
    simpa only [sum_const_zero,mul_zero,add_zero] using
      ((tendsto_finset_sum univ (fun t _ => hf t)).const_mul (k:ℝ)).add hLabelCuts

theorem finite_direct_fits_fixed (hv : ∀ i, (G i).Valid δ C)
    (hF : ∀ i, (P i).Fixed F)
    (hRepair : Tendsto (fun i => (G i).repairError) l (𝓝 0))
    (hSum : Tendsto (fun i => querySum (G i) (A i)) l (𝓝 0))
    (hProfile : ∀ w, Tendsto (fun i => profileCost (G i) (A i) w) l (𝓝 0))
    (hLabelCuts : Tendsto (fun i => labelCuts (G i) (A i) V) l (𝓝 0))
    (hLaws : ∀ w ∈ Hon.Generate.Center.groundTests V,
      Tendsto (fun i => lawBudget (G i) (A i) w) l (𝓝 0)) :
    FiniteDirectFits P V S (fun i => extend (G i) (A i)) δ C l :=
  finite_direct_fits_list G A V hv hF hRepair hSum (fun w _ => hProfile w) hLabelCuts hLaws

end LinearTest.Framing
