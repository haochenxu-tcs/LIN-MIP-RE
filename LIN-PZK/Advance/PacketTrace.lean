import Advance.PacketConnect
/-! The trace contains all original matched edges in the backward
reading convention, including occurrences of inverse letters. -/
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


noncomputable abbrev follows (n : ℕ) (j : Packet.Sorts (M.D n).K) (w : W (Ground r))
    (x : (M.D n).cnt j) :=
  Path.Trace (M.stage n) (M.acts n) (M.radius n) Sum.inl (M.action n j)
    (fun y => y.1.val.val) w x

theorem trace_limit (hcol : ColorStationary σ P C B S) (w : W (Ground r)) :
    Tendsto (fun n => ∑ j, (M.D n).wgt j * density {x | ¬ M.follows n j w x}) atTop (𝓝 0) :=
  Cut.trace_limit _ _ _ _ _ _ _ Sum.inl (M.edge hcol) w

theorem frames (w : W (Ground r)) :
    ∀ᶠ n in atTop, ∀ j x, M.follows n j w x →
      Framing.back (M.action n j) (M.transport n j) w x =
        M.N.twist (M.φ n) (Test.rename Sum.inl w)
          (read (M.action n j) w x).1.val.val x.1.val.val
          (M.basis n j (read (M.action n j) w x)) (M.basis n j x) := by
  filter_upwards [M.strict.tendsto_atTop.eventually (M.N.back_path Sum.inl w)] with n hn j x hx
  exact hn (M.action n j) (fun y => y.1.val.val) (M.basis n j) x hx

end Scheme
end LinearTest.Hon.FiniteImage
