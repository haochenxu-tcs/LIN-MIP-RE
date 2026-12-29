import Advance.PathDirectGuard

/-! # Marginals of the finite profile and guard label comparisons -/
noncomputable section
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Draw Draw.Plan ExpanderMass
open scoped BigOperators Classical Topology

variable {B X K J : Type} [CommGroup B]

def guardMiss (Y : K → Perm X) (a : K → X → MulAut B) (lab : J → X → B)
    (b : J) (w : Test.W K) (x : X) : ℝ :=
  if back Y a w x (lab b (read Y w x)) = lab b x then 0 else 1

variable {r k p : ℕ} {O : Type} [Fact p.Prime]
    {P : Plan r k O} {S : P.Points p} (G : Geometry S) (A : Connection G) (V : O → Shape r)

def profileCost (w : Test.W (Ground r)) : ℝ :=
  weighted G.mass fun j =>
    density {x | ¬ sameProfile k (G.patch j) (G.perm j) (A j) w x}

def labelCuts : ℝ := weighted G.mass fun j =>
  𝔼 z : P.target.Ω, ∑ i : Fin (P.target.ar z), ∑ t : Ground r,
    𝔼 x, guardMiss (G.perm j) (A j) (G.lab j) (P.target.name z i)
      (guardWord (V (P.target.ty (P.target.name z i))) t) x

theorem profileCost_nn {δ C : ℝ} (h : G.Valid δ C) (w : Test.W (Ground r)) :
    0 ≤ profileCost G A w :=
  sum_nonneg fun j _ => mul_nonneg (h.nn j) (density_nonneg _)

theorem labelCuts_nn {δ C : ℝ} (h : G.Valid δ C) : 0 ≤ labelCuts G A V := by
  refine sum_nonneg fun j _ => mul_nonneg (h.nn j) (expect_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => expect_nonneg fun _ _ => ?_)
  unfold guardMiss
  split <;> norm_num

end LinearTest.Framing
