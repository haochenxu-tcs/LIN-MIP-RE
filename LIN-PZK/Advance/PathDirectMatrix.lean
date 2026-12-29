import Advance.PathDirectNaming
import Advance.UnitNetwork
import Advance.UnitClass

/-! # The actual repaired ambient matrix for an unshifted address.
The maximizing modal name depends on the address and cell only, even
when approximating matrices depend on the sampled occurrences. -/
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
open Path
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

noncomputable abbrev Sheets (m : ℕ) (ε : ℕ → ℝ) :=
  M.N.Sheet M.reg (onBit σ P C B S) (fun n => M.φ (n+m)) ε

variable {m : ℕ} {ε : ℕ → ℝ} (R : M.Sheets m ε)

noncomputable abbrev Universe (n : ℕ) :=
  M.N.Extended M.reg (onBit σ P C B S) R n

noncomputable abbrev addrMove (n : ℕ) (b : M.Ports (n+m)) : Perm (M.Universe R n) :=
  Store.move (M.stage (n+m)) (R n) (Framing.atSite (S (M.φ (n+m))) b)

noncomputable def modalNames (n : ℕ) : M.Names (n+m) := fun b =>
  M.N.modeIn M.reg (onBit σ P C B S) R n (M.addrMove R n b)

noncomputable abbrev entryAt (n : ℕ) (z : ((concrete k p σ P C).pad B (M.φ (n+m))).target.Ω)
    (i : Fin k) := ((concrete k p σ P C).pad B (M.φ (n+m))).target.name z i

noncomputable def matrix_dist (n : ℕ) (z : ((concrete k p σ P C).pad B (M.φ (n+m))).target.Ω)
    (i : Fin k) (D : Matrix (M.Universe R n) (M.Universe R n) ℂ) : ℝ :=
  Internal.delta (pointColumns (M.addrMove R n (M.entryAt (m:=m) n z i))) D

noncomputable abbrev Admissible (n : ℕ) (D : Matrix (M.Universe R n) (M.Universe R n) ℂ) :=
  InShifts (M.N.embed M.reg (onBit σ P C B S) R n) (fun A => (R n A).act) D

theorem matrix_dist_nn (n : ℕ) (z : ((concrete k p σ P C).pad B (M.φ (n+m))).target.Ω)
    (i : Fin k) (D : Matrix (M.Universe R n) (M.Universe R n) ℂ) :
    0 ≤ M.matrix_dist R n z i D := by
  unfold matrix_dist Internal.delta
  exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

end Scheme
end LinearTest.Hon.FiniteImage
