import Advance.PathDirectAccess

/-! # Summing over the actual query positions controls the access error -/
noncomputable section
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Draw Draw.Plan
open scoped BigOperators Classical Topology

variable {r k p : ℕ} {O : Type} [Fact p.Prime]
section
variable {P : Plan r k O} {S : P.Points p} (G : Geometry S) (A : Connection G)

def querySum : ℝ := weighted G.mass fun j =>
  𝔼 z, 𝔼 x, ∑ i,
    (occurrence (G.patch j) (G.perm j) (A j) (G.lab j)
      (assignment S) (P.probe z) x i : ℝ) / (G.patch j x).size

theorem directAccess_nn {δ C : ℝ} (h : G.Valid δ C) : 0 ≤ directAccess G A :=
  sum_nonneg fun j _ => mul_nonneg (h.nn j)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => directPort_nn ..)

theorem directAccess_bound {δ C : ℝ} (h : G.Valid δ C) :
    directAccess G A ≤ querySum G A := by
  unfold directAccess querySum weighted
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h.nn j)
  exact expect_le_expect fun z _ => expect_le_expect fun x _ =>
    directPort_le (G.patch j) (G.perm j) (A j) (G.lab j) (assignment S) (P.probe z) x

theorem querySum_nn {δ C : ℝ} (h : G.Valid δ C) : 0 ≤ querySum G A :=
  (directAccess_nn G A h).trans (directAccess_bound G A h)

end
variable {P : ℕ → Plan r k O} {S : ∀ i, (P i).Points p}
    (G : ∀ i, Geometry (S i)) (A : ∀ i, Connection (G i)) {δ C : ℝ} {l : Filter ℕ}

theorem directAccess_limit (hv : ∀ i, (G i).Valid δ C)
    (hSum : Tendsto (fun i => querySum (G i) (A i)) l (𝓝 0)) :
    Tendsto (fun i => directAccess (G i) (A i)) l (𝓝 0) :=
  squeeze_zero (fun i => directAccess_nn _ _ (hv i)) (fun i => directAccess_bound _ _ (hv i)) hSum

end LinearTest.Framing
