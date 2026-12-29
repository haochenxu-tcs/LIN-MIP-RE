import Advance.PathDirectNames
import Advance.PathDirectModal
import Advance.PathDirectSquares

/-! # From the matrix estimate to actual addressed patch labels.
The matrix may depend on the query and position. Modal labels are
nevertheless functions of the address and the cell, because the maximizer
is always taken for the same addressed ambient permutation. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

namespace Scheme
open Expand.Stage
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme σ P C B S η)

open BitGame.ExternalPorts
variable [∀ i, Nonempty (Pt (S i).dim)] {m : ℕ} {ε : ℕ → ℝ} (R : M.Sheets m ε)

theorem site_matrices_abs (he : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (D : ∀ n, (M.plan (n+m)).target.Ω → Fin k → Matrix (M.Universe R n) (M.Universe R n) ℂ)
    (hD : ∀ n z i, M.Admissible R n (D n z i))
    (hclose : Tendsto (fun n => 𝔼 z, ∑ i, M.matrix_dist R n z i (D n z i)) atTop (𝓝 0)) :
    ∃ L : M.Labels, Tendsto (M.siteMean L) atTop (𝓝 0) := by
  refine M.site_bound_limit m (M.modalNames R) ε
    (fun n z i => M.matrix_dist R n z i (D n z i)) hε hclose ?_
  filter_upwards [hε.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn z i
  exact M.modal_fee R n (he n).le hn.le z i (D n z i) (hD n z i)

theorem site_matrices (he : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (D : ∀ n, (M.plan (n+m)).target.Ω → Fin k → Matrix (M.Universe R n) (M.Universe R n) ℂ)
    (hD : ∀ n z i, M.Admissible R n (D n z i))
    (hclose : Tendsto (fun n => 𝔼 z, ∑ i, M.matrix_dist R n z i (D n z i)^2) atTop (𝓝 0)) :
    ∃ L : M.Labels, Tendsto (M.siteMean L) atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (M.plan (n+m)).target.Ω := fun _ =>
    ⟨(fun _ => false,(fun _ => false,fun _ => false))⟩
  exact M.site_matrices_abs R he hε D hD
    (Framing.slots_limit (Z:=fun n => (M.plan (n+m)).target.Ω)
      (fun n z i => M.matrix_dist R n z i (D n z i))
      (fun n z i => M.matrix_dist_nn R n z i (D n z i)) hclose)

end Scheme
end LinearTest.Hon.FiniteImage
