import Advance.PathDirect
import Advance.PathDirectAccess
import Advance.PathDirectGuard

/-! # The exact inputs needed by the framed common-period step -/
noncomputable section
set_option maxHeartbeats 350000
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Character Draw Draw.Plan
open scoped BigOperators Classical Topology
attribute [local instance] allFrames

variable {r k p : ℕ} {O : Type} [Fact p.Prime]
    {P : Plan r k O} {S : P.Points p} (G : Geometry S) (A : Connection G)

def directPaths : ℝ := weighted G.mass fun j =>
  𝔼 z, 𝔼 x, directMismatch k (G.patch j) (G.perm j) (A j) (chart (P.probe z)) x

theorem directPaths_exact : (extend G A).profileErrorMean = directPaths G A := by
  unfold Geometry.profileErrorMean directPaths weighted
  refine sum_congr rfl fun j _ => ?_
  apply congrArg (fun t => G.mass j * t)
  exact expect_congr rfl (fun z _ =>
    discrepancy_exact k (G.patch j) (G.perm j) (A j) (chart (P.probe z)))

section
variable (P : ℕ → Plan r k O) (V : O → Shape r) {l : Filter ℕ}
    (S : ∀ i, (P i).Points p) (G : ∀ i, Geometry (S i))
    (A : ∀ i, Connection (G i)) {δ C : ℝ}

theorem direct_fits (hv : ∀ i, (G i).Valid δ C)
    (h₁ : Tendsto (fun i => (G i).repairError) l (𝓝 0))
    (h₂ : Tendsto (fun i => directAccess (G i) (A i)) l (𝓝 0))
    (h₃ : Tendsto (fun i => directPaths (G i) (A i)) l (𝓝 0))
    (h₄ : Tendsto (fun i => directCuts (G i) (A i) V) l (𝓝 0))
    (h₅ : ∀ w, Tendsto (fun i => lawBudget (G i) (A i) w) l (𝓝 0)) :
    DirectFits P V S (fun i => extend (G i) (A i)) δ C l := by
  refine ⟨fun i => extend_valid _ _ (hv i),?_,?_,?_,?_,?_⟩
  · simp_rw [same_repair]
    exact h₁
  · simp_rw [directAccess_exact]
    exact h₂
  · simp_rw [directPaths_exact]
    exact h₃
  · exact squeeze_zero (fun i => nn_guards (extend (G i) (A i)) (extend_valid _ _ (hv i)) V)
      (fun i => directCuts_bound (G i) (A i) V (hv i)) h₄
  · simp_rw [exact_laws]
    exact h₅

end
end LinearTest.Framing
