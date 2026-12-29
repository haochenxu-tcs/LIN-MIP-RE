import Advance.PacketSite
import Advance.PathDirectOffset

/-! # On each numbered copy, estimate a single queried position.
The guard and address laws are not needed for this bound. -/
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

noncomputable abbrev queryTrace (n : ℕ) (j : Packet.Sorts (M.D n).K) (d : Fin r → ℤ) :=
  Path.Trace (M.stage n) (M.acts n) (M.radius n) Sum.inl (M.action n j)
    (fun x => x.1.val.val) (Draw.translate d)

noncomputable def TracedSites (F : Finset (Fin r → ℤ)) (n : ℕ) (t : ℝ) : Prop :=
  ∀ d ∈ F, M.N.SitePath (M.φ n) Sum.inl (Draw.translate d) t

theorem traced_sites (F : Finset (Fin r → ℤ)) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, M.TracedSites F n (t n) := by
  apply Expand.slow_eventually le_rfl (M.TracedSites F)
  intro t ht
  exact (eventually_all_finset F).mpr fun d _ =>
    M.strict.tendsto_atTop.eventually (M.N.site_path Sum.inl (Draw.translate d) ht)

variable (L : M.Labels) (n : ℕ) (j : Packet.Sorts (M.D n).K)

noncomputable def positionCost (z : (M.plan n).target.Ω) (x : (M.D n).cnt j) (i : Fin k) : ℝ :=
  (Framing.occurrence ((M.D n).part j) (M.action n j) (M.transport n j)
    (L n j) (Framing.assignment (S (M.φ n))) ((M.plan n).probe z) x i:ℝ) /
      ((M.D n).part j x).size

noncomputable abbrev indexedSite (z : (M.plan n).target.Ω) (x : (M.D n).cnt j) (i : Fin k) : ℝ :=
  M.site L n j ((M.plan n).target.name z i) x

theorem position_bound {t : ℝ} (ht : 0 < t) {F : Finset (Fin r → ℤ)}
    (hF : (M.plan n).Fixed F) (hs : M.TracedSites F n t)
    (z : (M.plan n).target.Ω) (x : (M.D n).cnt j) (i : Fin k) :
    M.positionCost L n j z x i ≤
      (if ¬M.queryTrace n j ((M.plan n).step z i) x then (1:ℝ) else 0) +
      (t + rate n + rate n) +
      2 * M.indexedSite L n j z
        (ChartsRecovery.read (M.action n j) (Draw.translate ((M.plan n).step z i)) x) i := by
  let w := Draw.translate ((M.plan n).step z i)
  let y := ChartsRecovery.read (M.action n j) w x
  let b := (M.plan n).target.name z i
  let u := Framing.back (M.action n j) (M.transport n j) w x
  let R := Framing.atSite (S (M.φ n)) b
  let V := BitGame.shift (Framing.assignment (S (M.φ n))) ((M.plan n).probe z).native.u i
  let e := Function.Embedding.subtype (· ∈ y.1.val.val.val)
  have hx := M.models n j x
  by_cases h : M.queryTrace n j ((M.plan n).step z i) x
  · rw [if_neg (not_not.mpr h),zero_add]
    have ha := hs _ (hF z i) (M.action n j) (fun x => x.1.val.val) (M.basis n j) x h
    have hm := Framing.query_shift (S (M.φ n)) z i _ (M.along_action n w)
    exact Framing.occurrence_pass (u:=u) (U:=M.localMove n j y) hx (M.link_eq n j x)
      ((M.valid (M.wire L) n).exp2 j) ha hm (L n j b y)
  · rw [if_pos h]
    exact Framing.occurrence_fail hx ht.le (by unfold rate; positivity)
      (u (L n j b y)) V e R (M.localMove n j y (L n j b y))

end Scheme
end LinearTest.Hon.FiniteImage
