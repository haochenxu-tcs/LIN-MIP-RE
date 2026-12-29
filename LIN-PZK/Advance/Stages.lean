import Advance.Motion
import Advance.ClockLink
/-! Fixed simultaneous choices for one parity game family, independently
of the language, input, strategy and all limiting procedures. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8
open Hon.Generate Hon.FiniteImage
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 460000
set_option Elab.async false
variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)


def LocalStage (η : ℝ) : Prop :=
  let A := concrete (arity W.H) p (shapes W) (Hon.install Z R) C
  ∀ (e : ℕ → ℕ) (M : MatrixData (A.pad (book W) ∘ e) p)
      (S : ∀ n, (A.pad (book W) (e n)).Points p) (d : ℕ → ℝ),
    ((checks W p R C Z).along e).Readout M atTop S d →
    Prepared (shapes W) (Hon.install Z R) C ((book W).along e) η S

theorem local_stage {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) : LocalStage W p R C Z η := by
  unfold LocalStage
  intro A e M S d hs
  exact preparation (shapes W) (Hon.install Z R) C ((book W).along e) scale η hp hc
    (A.reindex (book W) scale e hs)

theorem odd_of_threshold {m : ℕ} {δ η : ℝ} (hp : Repair.Flags.Sufficient m p δ η) :
    (2 : ZMod p) ≠ 0 := by
  have h : 12 < p := hp.2.2.2.2.1
  intro he
  have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using he)
  exact (not_le.mpr (show 2 < p by omega)) (Nat.le_of_dvd (by decide) hd)

def GoalGap : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧
    (∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s) ∧
    Compiles (family W p R C Z) s ∧
    ∀ i, (∃ z, Certificate W i z) ↔ s < Game.value (family W p R C Z i)

theorem stages {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) (hz : RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤) :
    covered (checks W p R C Z) (Hon.equations Z) ∧
    (∀ i, Game.ArityFour (family W p R C Z i)) ∧
    (∀ i, halts i → Game.attained (family W p R C Z i)) ∧
    RealSystem W p (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)
      (family W p R C Z) ∧
    LocalStage W p R C Z η ∧
    (Internal.Improvement.OffdiagReconstruction → StageMotion W p R C Z η →
      GoalGap W p R C Z) := by
  have h2 := odd_of_threshold p hp
  exact ⟨reads_relations W p R C Z,fun i => (complete W p R C Z h2 i).1,
    fun i => (complete W p R C Z h2 i).2,family_real W p R C Z,
    local_stage W p R C Z hp hc,fun ho hm =>
    motion_gap W p R C Z hp hc h2 hz (rank_algebras_offdiag W p R C Z hz ho) hm⟩

/-- An actual choice of prime beyond any prescribed lower bound. Every
prime selected this way admits the indicated game with the fixed
outer law list, independently of the input machine. -/
theorem machine_stages (b : ℕ) :
    let W := univPoly
    ∃ (δ η : ℝ) (p : ℕ) (_hp : Fact p.Prime), b ≤ p ∧
      Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η ∧
      ∃ Z : Relations W p, RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤ ∧
        ∀ R : Lists W p,
          let C := fixedC 8 p (Keys W)
          covered (checks W p R C Z) (Hon.equations Z) ∧
          (∀ i, Game.ArityFour (family W p R C Z i)) ∧
          (∀ i, halts i → Game.attained (family W p R C Z i)) ∧
          RealSystem W p (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)
            (family W p R C Z) ∧
          LocalStage W p R C Z η ∧
          (Internal.Improvement.OffdiagReconstruction → StageMotion W p R C Z η →
            GoalGap W p R C Z) := by
  intro W
  obtain ⟨δ,η,N,hN⟩ := Repair.Flags.threshold (exponent 8 (Keys W))
  obtain ⟨p,hn,hh⟩ := Nat.exists_infinite_primes (max N b)
  letI : Fact p.Prime := ⟨hh⟩
  have h := hN p ((le_max_left _ _).trans hn)
  obtain ⟨Z,hz,_⟩ := select_tests W p (odd_of_threshold p h)
  exact ⟨δ,η,p,inferInstance,(le_max_right _ _).trans hn,h,Z,hz,
    fun R => stages W p R (fixedC 8 p (Keys W)) Z h (fixedC_phi _ _ _) hz⟩

end LinearTest.Recovery
