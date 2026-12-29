import Advance.PacketWalk
import Advance.PathDirectMean
import Advance.AcrossSiteCost
import Recovery.FrAddresses

/-! # Chosen cellwise names on a tail of the same subsequence -/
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

abbrev Ports (n : ℕ) :=
  ((concrete k p σ P C).pad B (M.φ n)).J × Residue ((concrete k p σ P C).pad B (M.φ n)).m

abbrev Names (n : ℕ) :=
  M.Ports n → ∀ A : (M.stage n).Cell, twoCenter (M.N.G.L (M.φ n) A).H

def nameError (n : ℕ) (a : M.Names n) (b : M.Ports n) (A : (M.stage n).Cell) : ℝ :=
  Path.siteError (Function.Embedding.subtype (· ∈ A.val))
    (Framing.atSite (S (M.φ n)) b) ((M.N.G.L (M.φ n) A).u (a b A).val)

theorem extend_names (m : ℕ) (a : ∀ n, M.Names (n+m)) :
    ∃ c : ∀ n, M.Names n, ∀ n, c (n+m) = a n := by
  have e (j : ℕ) : ∃ b : M.Names j, ∀ n, ∀ h : n+m = j, h ▸ a n = b := by
    by_cases h : ∃ n, n+m = j
    · obtain ⟨n,rfl⟩ := h
      refine ⟨a n,?_⟩
      intro i hi
      have h' : i = n := Nat.add_right_cancel hi
      subst i
      rfl
    · exact ⟨fun _ _ => 1, fun i hi => (h ⟨i,hi⟩).elim⟩
  choose c hc using e
  exact ⟨c,fun n => (hc (n+m) n rfl).symm⟩

abbrev NameFee (n : ℕ) (a : M.Names n) (b : M.Ports n) : ℝ :=
  ∑ A : (M.stage n).Cell, ((Fintype.card ((M.stage n).Space A):ℝ) /
    Fintype.card (Pt (S (M.φ n)).dim)) * M.nameError n a b A

theorem name_bound (n : ℕ) (a : M.Names n) (ε : ℝ)
    (b : ((concrete k p σ P C).pad B (M.φ n)).target.Ω → Fin k → ℝ)
    (hm : ∀ z i, M.NameFee n a (((concrete k p σ P C).pad B (M.φ n)).target.name z i)
      ≤ ε + 2 * b z i) :
    (∑ j, (M.D n).wgt j * (𝔼 z, 𝔼 x : (M.D n).cnt j, ∑ i : Fin k,
      M.nameError n a (((concrete k p σ P C).pad B (M.φ n)).target.name z i)
        x.1.val.val)) ≤ 288 * (k * ε + 2 * (𝔼 z, ∑ i, b z i)) := by
  haveI : Nonempty ((concrete k p σ P C).pad B (M.φ n)).target.Ω :=
    ⟨(fun _ => false,(fun _ => false,fun _ => false))⟩
  exact Cut.signal_bound_slots (M.stage n) (M.hue n) M.level (M.deg n) (M.D n).total
    (fun z (i : Fin k) => M.nameError n a
      (((concrete k p σ P C).pad B (M.φ n)).target.name z i))
    (fun _ _ _ => density_nonneg _) ε b hm

end Scheme
end LinearTest.Hon.FiniteImage
