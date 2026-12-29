import Advance.PathDirectSequence

/-! # A common period under the actual profile, access and cut errors

No bound depending on the arbitrary links carried by Geometry is used.
A discrepancy is the indicator of at least one profile mismatch among
the occurrences of a single sampled query. -/
noncomputable section
set_option maxHeartbeats 350000
namespace LinearTest.Draw.Plan
open Finset Filter Parity Test BitGame ExternalPorts ChartsRecovery Atom Equiv Character
open scoped BigOperators Classical Topology

variable {r k p : ℕ} {O : Type} [Fact p.Prime]

namespace Geometry
variable {P : Plan r k O} {S : P.Points p} (G : Geometry S)

def profileErrorMean := weighted G.mass fun j =>
  𝔼 a, discrepancy k (G.patch j) (G.perm j) (chart (P.probe a))

theorem direct_costs (V : O → Shape r) :
    weighted G.family.mass (G.family.directCost k (fun o => guardWord (V o))) =
      G.repairError + G.accessError + G.profileErrorMean + G.cutError V := by
  simp only [repairError,accessError,profileErrorMean,cutError,weighted,Family.directCost,
    Family.mismatchMean,mul_add,sum_add_distrib]
  rfl

end Geometry

variable (P : ℕ → Plan r k O) (V : O → Shape r) {l : Filter ℕ}
    (S : ∀ i, (P i).Points p) (G : ∀ i, Geometry (S i))

structure DirectFits (δ C : ℝ) (l : Filter ℕ) : Prop where
  valid : ∀ i, (G i).Valid δ C
  repair : Tendsto (fun i => (G i).repairError) l (𝓝 0)
  access : Tendsto (fun i => (G i).accessError) l (𝓝 0)
  path : Tendsto (fun i => (G i).profileErrorMean) l (𝓝 0)
  cuts : Tendsto (fun i => (G i).cutError V) l (𝓝 0)
  laws : ∀ w, Tendsto (fun i => (G i).relationError w) l (𝓝 0)

variable [Fintype O] {δ C : ℝ} {F : Finset (Fin r → ℤ)}

theorem point_tables_direct (ht : RelativeT.Property Gamma ⊤) (hl : l ≤ atTop)
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hF : ∀ i, (P i).Fixed F)
    (v : ∀ i, (P i).Base) (u : ∀ i, W (P i).Alphabet → Bool)
    (he : Tendsto (fun i => (S i).error (v i) (u i)) l (𝓝 0))
    (h : DirectFits P V S G δ C l) : Common P V l := by
  have hloss : Tendsto (fun i => (G i).family.loss) l (𝓝 0) := by
    refine squeeze_zero (fun _ => expect_nonneg fun _ _ => pointLoss_nn _ _ _ _)
      (fun i => (G i).loss_le (v i) (u i)) ?_
    simpa only [mul_zero] using he.const_mul 2
  have hg : Tendsto (fun i => weighted (G i).family.mass
      ((G i).family.directCost k (fun o => guardWord (V o)))) l (𝓝 0) := by
    simp only [Geometry.direct_costs]
    simpa only [add_zero] using (((h.repair.add h.access).add h.path).add h.cuts)
  exact direct_common (fun i => (G i).family) k (fun o => guardWord (V o)) translate V
    (ground r) (fun o => fixedGenerators (V o)) (by decide) ht (Levi.chartThree r)
    (fun o => Levi.stabilizerThree _ _ (V o).split) (fun o => eval_guard (V o))
    eval_translate hl h2 hd hd' hc
    (fun i => (G i).conditions (hF i) (h.valid i)) hloss hg h.laws

end LinearTest.Draw.Plan
