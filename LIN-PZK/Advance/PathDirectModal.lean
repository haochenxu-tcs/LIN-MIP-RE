import Advance.PathDirectMatrix
import Advance.UnitSite

/-! # Label names use the raw point permutation, independently of
the approximating matrices chosen for each occurrence. -/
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

theorem modal_fee (n : ℕ) (hε : 0 ≤ ε n) (ht : ε n ≤ 1/2)
    (z : ((concrete k p σ P C).pad B (M.φ (n+m))).target.Ω) (i : Fin k)
    (D : Matrix (M.Universe R n) (M.Universe R n) ℂ) (hD : M.Admissible R n D) :
    M.NameFee (n+m) (M.modalNames R n) (M.entryAt (m:=m) n z i) ≤
      ε n + 2 * M.matrix_dist R n z i D :=
  M.N.site_packet M.reg (onBit σ P C B S) R n hε ht
    (Framing.atSite (S (M.φ (n+m))) (M.entryAt (m:=m) n z i)) D (by
      unfold Admissible at hD
      convert hD using 1)

end Scheme
end LinearTest.Hon.FiniteImage
