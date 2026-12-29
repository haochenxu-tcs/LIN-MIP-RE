import Advance.PacketSite
import Advance.PathDirectLocal
import Advance.PacketTrace
import Advance.MaskGuard
import Advance.PathDirectCosts
/-! On traced paths the guard relation is forced by separation on the
original component. All ambient defects are observed on the old links. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 95000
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
variable (L : M.Labels)

noncomputable def commCost (n : ℕ) (j : Packet.Sorts (M.D n).K)
    (b : (M.plan n).J × Residue (M.plan n).m) (w : W (Ground r)) (x : (M.D n).cnt j) : ℝ :=
  let U := Framing.motion (S (M.φ n)) w
  let R := Framing.atSite (S (M.φ n)) b
  let D := (M.D n).part j x
  (Character.ham ((U * R) ∘ D.link) ((R * U) ∘ D.link):ℝ) / D.size

theorem far (n : ℕ) (j : Packet.Sorts (M.D n).K) (x : (M.D n).cnt j)
    {a b : Packet.Model (M.D n).K j} (hn : a ≠ b) :
    1 - M.ε (M.φ n) ≤ Hamming.d (M.localMove n j x a) (M.localMove n j x b) := by
  refine (M.reg.bound (M.φ n) x.1.val.val).sep _ _ ?_
  exact fun he => hn ((M.basis n j x).symm.injective (Subtype.ext he))

theorem shift_across (w : W (Ground r)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ j x, M.follows n j w x →
      ∀ (R : Perm (Pt (S (M.φ n)).dim)) (a : Packet.Model (M.D n).K j),
             let U := Framing.motion (S (M.φ n)) w
             let y := read (M.action n j) w x
             Path.siteError (Function.Embedding.subtype (· ∈ x.1.val.val.val)) (U⁻¹ * R * (U⁻¹)⁻¹)
                 (M.localMove n j x (Framing.back (M.action n j) (M.transport n j) w x a)) ≤
               t + 2 * Path.siteError (Function.Embedding.subtype (· ∈ y.1.val.val.val)) R
                 (M.localMove n j y a) := by
  filter_upwards [M.strict.tendsto_atTop.eventually (M.N.site_path Sum.inl w ht)]
    with n hn j x hx R a
  have hs := hn (M.action n j) (fun y => y.1.val.val) (M.basis n j) x hx R a
  exact (congrArg (fun v => Path.siteError (Function.Embedding.subtype (· ∈ x.1.val.val.val))
    (v * R * v⁻¹) (M.localMove n j x (Framing.back (M.action n j) (M.transport n j) w x a)))
    (M.along_action n w).symm).trans_le hs

end Scheme
end LinearTest.Hon.FiniteImage
