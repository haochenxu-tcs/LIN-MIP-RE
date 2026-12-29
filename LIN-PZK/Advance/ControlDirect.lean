import Advance.ControlRanks
import Advance.PathDirect

/-! D.2 for the true direct profile cost and a finite list of chart
relations. The packet is indexed by the full type palette. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
namespace LinearTest.Draw.Plan
open Finset Filter Parity Test BitGame ExternalPorts ChartsRecovery Atom Equiv Character
open scoped BigOperators Classical Topology

variable {r k p : ℕ} {O : Type} [Fact p.Prime] [Fintype O]
    (P : ℕ → Plan r k O) (V : O → Shape r)
    (S : ∀ i, (P i).Points p) (G : ∀ i, Geometry (S i))

structure FiniteDirectFits (δ C : ℝ) (l : Filter ℕ) : Prop where
  valid : ∀ i, (G i).Valid δ C
  repair : Tendsto (fun i => (G i).repairError) l (𝓝 0)
  access : Tendsto (fun i => (G i).accessError) l (𝓝 0)
  path : Tendsto (fun i => (G i).profileErrorMean) l (𝓝 0)
  cuts : Tendsto (fun i => (G i).cutError V) l (𝓝 0)
  laws : ∀ w ∈ Hon.Generate.Center.groundTests V,
    Tendsto (fun i => (G i).relationError w) l (𝓝 0)

variable {δ C : ℝ} {F : Finset (Fin r → ℤ)} {l : Filter ℕ}

theorem DirectFits.finite (h : DirectFits P V S G δ C l) :
    FiniteDirectFits P V S G δ C l :=
  ⟨h.valid,h.repair,h.access,h.path,h.cuts,fun w _ => h.laws w⟩

theorem point_tables_finite (hl : l ≤ atTop)
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hF : ∀ i, (P i).Fixed F)
    (v : ∀ i, (P i).Base) (u : ∀ i, W (P i).Alphabet → Bool)
    (he : Tendsto (fun i => (S i).error (v i) (u i)) l (𝓝 0))
    (h : FiniteDirectFits P V S G δ C l) : Common P V l := by
  have hloss : Tendsto (fun i => (G i).family.loss) l (𝓝 0) := by
    refine squeeze_zero (fun _ => expect_nonneg fun _ _ => pointLoss_nn _ _ _ _)
      (fun i => (G i).loss_le (v i) (u i)) ?_
    simpa only [mul_zero] using he.const_mul 2
  have hg : Tendsto (fun i => weighted (G i).family.mass
      ((G i).family.directCost k (fun o => guardWord (V o)))) l (𝓝 0) := by
    simp only [Geometry.direct_costs]
    simpa only [add_zero] using (((h.repair.add h.access).add h.path).add h.cuts)
  exact Hon.Generate.Center.common_tables V (fun i => (G i).family) k hl h2 hd hd' hc
    (fun i => (G i).conditions (hF i) (h.valid i)) hloss hg h.laws

end LinearTest.Draw.Plan
