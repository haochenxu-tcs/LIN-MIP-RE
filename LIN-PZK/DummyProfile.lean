import DummyWalk

/-! ## Transport of arbitrary fixed length masks from the dummy scheme -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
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

section
variable (n : ℕ) (j : Packet.Sorts (M.D n).K) (x y : (M.D n).cnt j)
    (w : W (Controls r))

theorem local_agreeInternal {q : ℕ} {t : ℝ} (ht : maskCost q (rate n) t < distance r p J η)
    (hi : Path.IsIso (M.N.theta (M.φ n) w x.1.val.val y.1.val.val))
    (hf : M.N.testsAt w (field σ P C B S) t (M.φ n) x.1.val.val y.1.val.val) :
    sig q (Framing.turn ((M.D n).part j x) (M.change n j x y w)) =
      sig q ((M.D n).part j y) := by
  exact paired_frames (P:=(M.D n).part j x) (Q:=(M.D n).part j y)
    (j:=M.linkToCell n j x) (i:=M.linkToCell n j y)
    (e:=Function.Embedding.subtype (· ∈ x.1.val.val.val))
    (f:=Function.Embedding.subtype (· ∈ y.1.val.val.val))
    (F:=field σ P C B S (M.φ n))
    (U:=Path.execute (onControls σ P C B S) w (M.φ n))
    (M.N.actCenter (M.φ n) x.1.val.val) (M.N.actCenter (M.φ n) y.1.val.val)
    (M.basis n j x) (M.basis n j y) (M.change n j x y w)
    (M.N.theta (M.φ n) w x.1.val.val y.1.val.val)
    (M.N.twist_apply _ _ hi) (M.turned n j x (M.change n j x y w)) (M.models n j y)
    hf.1 hf.2 ht

end

theorem masksInternal (q : ℕ) (hc : M.TracksColorsInternal) (w : W (Ground r)) :
    ∀ᶠ n in atTop, ∀ j x, M.follows n j w x →
      Framing.sameProfile q ((M.D n).part j) (M.action n j) (M.transport n j) w x := by
  obtain ⟨t,ht,hd⟩ := maskCost_threshold (k:=q) rate_limit
    (fun i => by unfold rate; positivity) (survey_distance σ P C B S M.T M.surv)
  have hφ := M.strict.tendsto_atTop
  let v := Test.rename (Sum.inl : Ground r → Controls r) w
  filter_upwards [hd,M.frames w,hφ.eventually (M.N.theta_iso v),
    hφ.eventually (M.N.tests v (field σ P C B S) (hc w) ht)] with n h₀ h₁ h₂ h₃ j x hx
  unfold Framing.sameProfile
  rw [h₁ j x hx]
  exact M.local_agreeInternal n j (read (M.action n j) w x) x v h₀
    (h₂ _ _ hx.chain) (h₃ _ _ hx.chain)

theorem profile_limitInternal (q : ℕ) (hcol : ColorStationaryInternal σ P C B S)
    (hc : M.TracksColorsInternal) (w : W (Ground r)) :
    Tendsto (fun n => ∑ j, (M.D n).wgt j * density {x | ¬
      Framing.sameProfile q ((M.D n).part j) (M.action n j) (M.transport n j) w x})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun j _ =>
    mul_nonneg ((M.valid M.wired.some n).nn j) (density_nonneg _)) ?_ (M.trace_limitInternal hcol w)
  filter_upwards [M.masksInternal q hc w] with n hn
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ((M.valid M.wired.some n).nn j)
  exact Decomp.mono fun x h hx => h (hn j x hx)

end Scheme
end LinearTest.Hon.FiniteImage
