import DummyAddress
import Advance.PacketMiss
import Advance.ControlAmbient

/-! Variant of Advance.PacketMiss for the optional external address space.
Cell separation and the link-square estimate are unchanged. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
namespace PZK.DummyAddress
open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open Expand.Stage BitGame.ExternalPorts
open scoped Classical Topology BigOperators Matrix
attribute [local irreducible] System.time System.span
attribute [local instance high] LinearTest.Path.Network.pointDecEq
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme (k:=k) σ P C B S η)


variable (L : Labels M)

def commCost (n : ℕ) (j : Packet.Sorts (M.D n).K)
    (b : Addr M n) (w : W (Ground r)) (x : (M.D n).cnt j) : ℝ :=
  let U := Framing.motion (S (M.φ n)) w
  let R := move M n b
  let D := (M.D n).part j x
  (Character.ham ((U * R) ∘ D.link) ((R * U) ∘ D.link) : ℝ) / D.size

theorem miss_le (w : W (Ground r)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ j b x,
    Framing.guardMiss (M.action n j) (M.transport n j) (L n j) b w x ≤
      2 * (t + 2 * site M L n j b (read (M.action n j) w x) +
          site M L n j b x + commCost M n j b w x) +
        (if ¬ M.follows n j w x then 1 else 0) := by
  have hl := (M.reg.tends.comp M.strict.tendsto_atTop).eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [M.shift_across w (half_pos ht),hl,
    rate_limit.eventually_lt_const (half_pos ht)] with n hn hε hr j b x
  let y := read (M.action n j) w x
  let a := Framing.back (M.action n j) (M.transport n j) w x (L n j b y)
  let U := Framing.motion (S (M.φ n)) w
  let R := move M n b
  have hx : 0 ≤ site M L n j b x := density_nonneg _
  have hy : 0 ≤ site M L n j b y := density_nonneg _
  have hz : 0 ≤ commCost M n j b w x := by unfold commCost; dsimp only; positivity
  have nn : 0 ≤ 2 * (t + 2 * site M L n j b y + site M L n j b x + commCost M n j b w x) :=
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
      have e : 1 - M.ε (M.φ n) ≤ t/2 + 2 * site M L n j b y + site M L n j b x +
          (commCost M n j b w x + rate n) := he.trans (add_le_add (add_le_add ha le_rfl) le_rfl)
      change M.ε (M.φ n) < 1/2 at hε
      change (1:ℝ) ≤ 2 * (t + 2 * site M L n j b y + site M L n j b x + commCost M n j b w x)
      linarith only [hε,hr,e]
  · rw [if_pos hf]
    split
    · exact add_nonneg nn zero_le_one
    · exact le_add_of_nonneg_left nn


def cost (n : ℕ) (b : Addr M n) (w : W (Ground r)) :=
  ∑ j, (M.D n).wgt j * (𝔼 x, Framing.guardMiss (M.action n j) (M.transport n j) (L n j) b w x)

theorem cost_nn (n : ℕ) (b : Addr M n) (w : W (Ground r)) : 0 ≤ cost M L n b w := by
  refine sum_nonneg fun j _ => mul_nonneg ((M.valid M.wired.some n).nn j)
    (expect_nonneg fun _ _ => ?_)
  unfold Framing.guardMiss
  split <;> norm_num

def trace (n : ℕ) (w : W (Ground r)) :=
  ∑ j, (M.D n).wgt j * density {x | ¬ M.follows n j w x}

theorem trace_nn (n : ℕ) (w : W (Ground r)) : 0 ≤ trace M n w :=
  sum_nonneg fun j _ => mul_nonneg ((M.valid M.wired.some n).nn j) (density_nonneg _)

private theorem mean_bound {I : Type} [Fintype I] (μ x y z w : I → ℝ)
    (hn : ∀ i, 0 ≤ μ i) (hp : ∑ i, μ i = 1) (t : ℝ)
    (h : ∀ i, w i ≤ 2*t + 6*x i + 2*y i + z i) :
    (∑ i, μ i*w i) ≤ 2*t + 6*(∑ i, μ i*x i) + 2*(∑ i, μ i*y i) + ∑ i, μ i*z i := by
  refine (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hn i)).trans ?_
  simp only [mul_add,sum_add_distrib,mul_left_comm (μ _) (6:ℝ),
    mul_left_comm (μ _) (2:ℝ),← mul_sum,← sum_mul,hp,one_mul]
  ring_nf
  all_goals exact le_rfl

theorem cost_bound (w : W (Ground r)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ b : Addr M n, cost M L n b w ≤
      2*t + 6*fee M L n b +
      2*(2304*Framing.gap (Framing.motion (S (M.φ n)) w) (move M n b)) +
      trace M n w := by
  filter_upwards [miss_le M L w ht] with n hn b
  have hv := M.valid M.wired.some n
  letI : ∀ j, Nonempty ((M.D n).cnt j) := (M.geo M.wired.some n).nx
  have hc : (∑ j, (M.D n).wgt j * (𝔼 x, commCost M n j b w x)) ≤
      2304 * Framing.gap (Framing.motion (S (M.φ n)) w) (move M n b) :=
    Framing.onLinks_le (M.geo M.wired.some n) hv.cov _ _
  refine le_trans ?_ (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))) le_rfl)
  exact mean_bound (M.D n).wgt
    (fun j => 𝔼 x, site M L n j b x) (fun j => 𝔼 x, commCost M n j b w x)
    (fun j => density {x | ¬ M.follows n j w x})
    (fun j => 𝔼 x, Framing.guardMiss (M.action n j) (M.transport n j) (L n j) b w x)
    hv.nn hv.prob t (fun j => Framing.guard_point_mean (read (M.action n j) w)
      (site M L n j b) (commCost M n j b w) _ (M.follows n j w) (hn j b))

end PZK.DummyAddress
