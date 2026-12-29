import Advance.PacketPlan
import Advance.PacketRanks
import Advance.PacketColors
import Advance.TransLimit
/-! Completed permutations on numbered copies, on precisely the
rank spaces used by the decoded patches. -/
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

abbrev stage (n : ℕ) := M.T.S (M.φ n)
abbrev hue (n : ℕ) := field σ P C B S (M.φ n)
abbrev deg (n : ℕ) := Packet.rank (M.D n).K
abbrev acts (n : ℕ) := onControls σ P C B S (M.φ n)
abbrev radius (n : ℕ) := M.ρ (M.φ n)
abbrev level (_ : Scheme σ P C B S η) := cutoff (distance r p J η)

def moves (n : ℕ) (j : Packet.Sorts (M.D n).K) (z : Controls r) :
    Perm ((M.D n).cnt j) :=
  Cut.moves (M.stage n) (M.hue n) M.level (M.deg n) (M.acts n z) (M.radius n) j

theorem edge (hcol : ColorStationary σ P C B S) :
    Cut.EdgeLimit M.stage M.hue M.level M.deg M.acts M.radius M.moves atTop := by
  have hp := cutoff_pos (survey_distance σ P C B S M.T M.surv)
  have hm := M.N.matching
  have hφ := M.strict.tendsto_atTop
  refine Cut.edge_limit _ _ _ _ _ _ _ hp (hm.vanishes.comp hφ)
    (Eventually.of_forall fun n => ⟨(M.D n).total,(M.aligned n).1,(hm.positive _).le⟩)
    ?_ ?_ ?_ (fun z => (hcol z).comp hφ)
  · intro z
    filter_upwards [hφ.eventually (preserves_rank σ P C B S M.T (η:=η) M.N M.reg z)]
      with n hn
    exact hn _ (M.D n) (M.aligned n)
  · intro z
    filter_upwards [hφ.eventually hm.edges] with n hn j x y hd
    exact Cut.moves_apply _ _ _ _ _ _ _ hn.1 hd
  · intro z
    refine squeeze_zero' (Eventually.of_forall fun _ => density_nonneg _) ?_ (hm.vanishes.comp hφ)
    filter_upwards [hφ.eventually hm.edges] with n hn
    exact hn.2 z

theorem walk (hcol : ColorStationary σ P C B S) (w : W (Controls r)) :
    Tendsto (fun n => Cut.walkCost (M.stage n) (M.hue n) M.level (M.deg n)
      (M.acts n) (M.radius n) (M.moves n) w) atTop (𝓝 0) :=
  Cut.walk_limit _ _ _ _ _ _ _ (M.edge hcol) w

theorem compare (hcol : ColorStationary σ P C B S) {v w : W (Controls r)}
    (he : Tower.EqualAtLimit atTop (onControls σ P C B S) v w) :
    Tendsto (fun n => ∑ j, (M.D n).wgt j * Hamming.d (word (orient (M.moves n j)) v)
      (word (orient (M.moves n j)) w)) atTop (𝓝 0) :=
  Cut.compare_limit _ _ _ _ _ _ _ (M.edge hcol) v w
    (M.strict.tendsto_atTop.eventually (M.N.all_endpoints he))

end Scheme
end LinearTest.Hon.FiniteImage
