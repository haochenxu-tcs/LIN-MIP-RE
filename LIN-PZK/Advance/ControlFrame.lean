import Advance.ControlDirect
import Advance.PathDirectFrame

/-! Direct frame reduction with only the finitely many ground tests
required by the observed Kazhdan subgroups and central lattice law. -/
noncomputable section
set_option maxHeartbeats 340000
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Character Draw Draw.Plan
open scoped BigOperators Classical Topology
attribute [local instance] allFrames

variable {r k p : ℕ} {O : Type} [Fact p.Prime] [Fintype O]
    (P : ℕ → Plan r k O) (V : O → Shape r) {l : Filter ℕ}
    (S : ∀ i, (P i).Points p) (G : ∀ i, Geometry (S i))
    (A : ∀ i, Connection (G i)) {δ C : ℝ}

theorem finite_direct_fits (hv : ∀ i, (G i).Valid δ C)
    (h₁ : Tendsto (fun i => (G i).repairError) l (𝓝 0))
    (h₂ : Tendsto (fun i => directAccess (G i) (A i)) l (𝓝 0))
    (h₃ : Tendsto (fun i => directPaths (G i) (A i)) l (𝓝 0))
    (h₄ : Tendsto (fun i => directCuts (G i) (A i) V) l (𝓝 0))
    (h₅ : ∀ w ∈ Hon.Generate.Center.groundTests V,
      Tendsto (fun i => lawBudget (G i) (A i) w) l (𝓝 0)) :
    FiniteDirectFits P V S (fun i => extend (G i) (A i)) δ C l := by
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

theorem finite_direct_common {F : Finset (Fin r → ℤ)} (hl : l ≤ atTop)
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hF : ∀ i, (P i).Fixed F)
    (v : ∀ i, (P i).Base) (u : ∀ i, Test.W (P i).Alphabet → Bool)
    (he : Tendsto (fun i => (S i).error (v i) (u i)) l (𝓝 0))
    (hv : ∀ i, (G i).Valid δ C)
    (h₁ : Tendsto (fun i => (G i).repairError) l (𝓝 0))
    (h₂ : Tendsto (fun i => directAccess (G i) (A i)) l (𝓝 0))
    (h₃ : Tendsto (fun i => directPaths (G i) (A i)) l (𝓝 0))
    (h₄ : Tendsto (fun i => directCuts (G i) (A i) V) l (𝓝 0))
    (h₅ : ∀ w ∈ Hon.Generate.Center.groundTests V,
      Tendsto (fun i => lawBudget (G i) (A i) w) l (𝓝 0)) :
    Common P V l :=
  point_tables_finite P V S _ hl h2 hd hd' hc hF v u he
    (finite_direct_fits P V S G A hv h₁ h₂ h₃ h₄ h₅)

end LinearTest.Framing
