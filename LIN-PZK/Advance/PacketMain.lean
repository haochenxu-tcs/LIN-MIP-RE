import Advance.PacketSound
/-! The universal choices for the sequential extraction and uniform gap.
No hypothesis on the behavior of a strategy or on a limiting algebra
is needed to choose the game family. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8
open Hon.Generate Hon.FiniteImage Internal
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option Elab.async false

variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)


def Decodes : Prop :=
  ∀ (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (family W p R C Z (e i))),
    Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Common ((experiments W p R C Z ∘ e) ∘ φ) layout atTop ∧
      ∀ᶠ i in atTop, (∃ z, Certificate W (e (φ i)) z) ∧ halts (e (φ i))

theorem machine_sound (b : ℕ) :
    let W := univPoly
    ∃ (δ η : ℝ) (p : ℕ) (_hp : Fact p.Prime), b ≤ p ∧
      Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η ∧
      ∃ Z : Relations W p, RelativeT.Property (Presented (Hon.equations Z)) ⊤ ∧
        ∀ R : Lists W p, let P := Center.addGround layout R
                         let C := fixedC 8 p (Keys W)
                         Frontier W p P C Z η ∧ GoalGap W p P C Z ∧ Decodes W p P C Z := by
  intro W
  obtain ⟨δ,η,p,hp,hb,hs,Z,hz,h⟩ := machine_frontier b
  letI : Fact p.Prime := hp
  refine ⟨δ,η,p,hp,hb,hs,Z,hz,?_⟩
  intro R P C
  exact ⟨h P,sound_gap W p P C Z hs (fixedC_phi _ _ _) hz (Center.hasGround layout R),
    sequential_witness W p P C Z hs (fixedC_phi _ _ _) hz (Center.hasGround layout R)⟩

structure ReductionAt (s : ℝ) : Prop where
  arity : ∀ i, Game.ArityFour (family W p R C Z i)
  perfect : ∀ i, halts i → Game.attained (family W p R C Z i)
  sound : ∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s
  compile : Compiles (family W p R C Z) s
  timed : RealSystem W p (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)
    (family W p R C Z)
  decode : Decodes W p R C Z
  witness : ∀ i, (∃ z, Certificate W i z) ↔ s < Game.value (family W p R C Z i)

theorem parity_reduction :
    let W := univPoly
    ∃ (s : ℝ), 0 < s ∧ s < 1 ∧ ∃ (p : ℕ) (_hp : Fact p.Prime)
      (R : Lists W p) (C : OuterLists W p) (Z : Relations W p), ReductionAt W p R C Z s := by
  intro W
  obtain ⟨_,_,p,hp,_,_,Z,_,h⟩ := machine_sound 0
  letI : Fact p.Prime := hp
  let R : Lists W p := ⟨∅,∅⟩
  obtain ⟨hf,⟨s,h₀,h₁,hn,hc,hw⟩,hd⟩ := h R
  exact ⟨s,h₀,h₁,p,hp,Center.addGround layout R,fixedC 8 p (Keys W),Z,
    hf.arity,hf.yes,hn,hc,hf.timed,hd,hw⟩

end LinearTest.Recovery
