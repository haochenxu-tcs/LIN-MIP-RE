import Advance.StrategyRead
/-! The fixed game already has a matrix reconstruction theorem.
Every near-perfect sequence has a subsequence with points and codes.
Any remaining obstruction to a uniform gap persists on ordinary sequences. -/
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

structure Frontier (η : ℝ) : Prop where
  laws : covered (checks W p R C Z) (Hon.equations Z)
  arity : ∀ i, Game.ArityFour (family W p R C Z i)
  yes : ∀ i, halts i → Game.attained (family W p R C Z i)
  timed : RealSystem W p (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)
    (family W p R C Z)
  algebra : Algebras W p R C Z
  extraction : FromPlayers W p R C Z η
  localCodes : LocalStage W p R C Z η
  obstruction : ¬ GoalGap W p R C Z → BadSequence (checks W p R C Z) layout p
  finish : StageMotion W p R C Z η → GoalGap W p R C Z

theorem frontier {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤) :
    Frontier W p R C Z η := by
  have h2 := odd_of_threshold p hp
  have hu := unit_algebras W p R C Z hz
  refine ⟨reads_relations W p R C Z,fun i => (complete W p R C Z h2 i).1,
    fun i => (complete W p R C Z h2 i).2,family_real W p R C Z,hu,
    from_players W p R C Z hp hc hz,local_stage W p R C Z hp hc,?_,
    motion_gap W p R C Z hp hc h2 hz hu⟩
  intro hf
  rcases ordinary_alternative W p R C Z h2 hz with ⟨s,h₀,h₁,hn⟩ | ha | hb
  · exfalso
    have hyes := fun i => (complete W p R C Z h2 i).2
    refine hf ⟨s,h₀,h₁,hn,preprocess _ _ (fun i => (complete W p R C Z h2 i).1) hyes hn,?_⟩
    intro i
    rw [← witness_iff]
    constructor
    · intro hi
      exact h₁.trans_eq (Game.attained_value (hyes i hi)).symm
    · intro hi
      exact by_contra fun hno => (not_lt.mpr (hn i hno)) hi
  · exact (ha hu).elim
  · exact hb

theorem machine_frontier (b : ℕ) :
    let W := univPoly
    ∃ (δ η : ℝ) (p : ℕ) (_hp : Fact p.Prime), b ≤ p ∧
      Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η ∧
      ∃ Z : Relations W p, RelativeT.Property (Presented (Hon.equations Z)) ⊤ ∧
        ∀ R : Lists W p, Frontier W p R (fixedC 8 p (Keys W)) Z η := by
  intro W
  obtain ⟨δ,η,N,hN⟩ := Repair.Flags.threshold (exponent 8 (Keys W))
  obtain ⟨p,hn,hh⟩ := Nat.exists_infinite_primes (max N b)
  letI : Fact p.Prime := ⟨hh⟩
  have h := hN p ((le_max_left _ _).trans hn)
  obtain ⟨Z,hz,_⟩ := select_tests W p (odd_of_threshold p h)
  exact ⟨δ,η,p,inferInstance,(le_max_right _ _).trans hn,h,Z,hz,
    fun R => frontier W p R (fixedC 8 p (Keys W)) Z h (fixedC_phi _ _ _) hz⟩

end LinearTest.Recovery
