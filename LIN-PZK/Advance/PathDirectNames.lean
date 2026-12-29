import Advance.PacketSite
import Advance.PathDirectNaming

/-! # Lift a chosen family of centers to the actual copy frames.
The same names are used on all occurrences of a repeated address. -/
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

noncomputable def wireNames (a : ∀ n, M.Names n) : M.Labels :=
  fun n j b x => M.basis n j x (a n b x.1.val.val)

theorem site_wireNames (a : ∀ n, M.Names n) (n : ℕ) (j : Packet.Sorts (M.D n).K)
    (b : M.Ports n) (x : (M.D n).cnt j) :
    M.site (M.wireNames a) n j b x = M.nameError n (a n) b x.1.val.val := by
  unfold site nameError localMove wireNames
  rw [MulEquiv.symm_apply_apply]

theorem siteMean_wireNames (a : ∀ n, M.Names n) (n : ℕ) :
    M.siteMean (M.wireNames a) n =
    ∑ j, (M.D n).wgt j * (𝔼 z, 𝔼 x : (M.D n).cnt j,
      ∑ i : Fin k, M.nameError n (a n) ((M.plan n).target.name z i) x.1.val.val) := by
  refine sum_congr rfl fun j _ => congrArg (fun b => (M.D n).wgt j * b)
    (expect_congr rfl fun z _ => expect_congr rfl fun x _ => sum_congr rfl fun i _ => ?_)
  exact M.site_wireNames a n j _ x

theorem site_bound_limit (m : ℕ) (a : ∀ n, M.Names (n+m)) (ε : ℕ → ℝ)
    (b : ∀ n, (M.plan (n+m)).target.Ω → Fin k → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n => 𝔼 z, ∑ i, b n z i) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, ∀ z i,
      M.NameFee (n+m) (a n) ((M.plan (n+m)).target.name z i) ≤ ε n + 2 * b n z i) :
    ∃ L : M.Labels, Tendsto (M.siteMean L) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := M.extend_names m a
  have hl := ((hε.const_mul (k:ℝ)).add (hb.const_mul 2)).const_mul 288
  simp only [mul_zero,add_zero] at hl
  refine ⟨M.wireNames c,(tendsto_add_atTop_iff_nat m).mp ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hl
  · exact sum_nonneg fun j _ => mul_nonneg
      ((M.valid (M.wire (M.wireNames c)) (n+m)).nn j)
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        sum_nonneg fun _ _ => density_nonneg _)
  filter_upwards [hm] with n hn
  rw [M.siteMean_wireNames,hc]
  exact M.name_bound (n+m) (a n) (ε n) (b n) hn

end Scheme
end LinearTest.Hon.FiniteImage
