import Advance.PacketGuard
/-! On correctly traced paths, a nonzero discrepancy between two
labels has a macroscopic witness in original-cell Hamming distance. -/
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
variable (L : M.Labels)

theorem miss_le (w : W (Ground r)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ j b x,
    Framing.guardMiss (M.action n j) (M.transport n j) (L n j) b w x ≤
      2 * (t + 2 * M.site L n j b (read (M.action n j) w x) +
          M.site L n j b x + M.commCost n j b w x) +
        (if ¬ M.follows n j w x then 1 else 0) := by
  have hl := (M.reg.tends.comp M.strict.tendsto_atTop).eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [M.shift_across w (half_pos ht),hl,
    rate_limit.eventually_lt_const (half_pos ht)] with n hn hε hr j b x
  let y := read (M.action n j) w x
  let a := Framing.back (M.action n j) (M.transport n j) w x (L n j b y)
  let U := Framing.motion (S (M.φ n)) w
  let R := Framing.atSite (S (M.φ n)) b
  have hx : 0 ≤ M.site L n j b x := density_nonneg _
  have hy : 0 ≤ M.site L n j b y := density_nonneg _
  have hz : 0 ≤ M.commCost n j b w x := by unfold commCost; dsimp only; positivity
  have nn : 0 ≤ 2 * (t + 2 * M.site L n j b y + M.site L n j b x + M.commCost n j b w x) :=
    by positivity
  unfold Framing.guardMiss
  by_cases hf : M.follows n j w x
  · rw [if_neg (not_not.mpr hf),add_zero]
    split
    · exact nn
    next h =>
      have hu := M.far n j x (a:=a) (b:=L n j b x) h
      have hd := Path.site_sep_links (Function.Embedding.subtype (· ∈ x.1.val.val.val)) R U
        (M.localMove n j x a) (M.localMove n j x (L n j b x)) (M.linkToCell n j x)
        ((M.D n).part j x).link (M.link_eq n j x) (M.models n j x).lower
      have he := hu.trans hd
      have ha := hn j x hf R (L n j b y)
      have e : 1 - M.ε (M.φ n) ≤ t/2 + 2 * M.site L n j b y + M.site L n j b x +
          (M.commCost n j b w x + rate n) := he.trans (add_le_add (add_le_add ha le_rfl) le_rfl)
      change M.ε (M.φ n) < 1/2 at hε
      change (1:ℝ) ≤ 2 * (t + 2 * M.site L n j b y + M.site L n j b x + M.commCost n j b w x)
      linarith only [hε,hr,e]
  · rw [if_pos hf]
    split
    · exact add_nonneg nn zero_le_one
    · exact le_add_of_nonneg_left nn

end Scheme
end LinearTest.Hon.FiniteImage
