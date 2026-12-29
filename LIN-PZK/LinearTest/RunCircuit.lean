import LinearTest.RunRegisters

/-! # Soundness of a finite rational gate circuit on executable probes -/
noncomputable section
namespace LinearTest.Run
open GateFit Probe
open Registers (Gate)

variable {M : ℕ} [NeZero M] {α : Type} (u : α) (P : α → Register M) {ξ : ℝ}

theorem gate_ok (Q : Corr M) (g : Gate α) (h : rate (gateTest u P Q g) ≤ ξ) :
    GateTest ξ u (fun i => (P i).read) g := by
  cases g with
  | zero i =>
    rw [GateTest]
    apply oneTest h
    intro _ t _ he
    exact approx_ok he
  | one i =>
    rw [GateTest]
    apply oneTest h
    intro _ t _ he
    change approx (circ ((P i).W.f t) - circ ((P u).W.f t)) = true at he
    simpa only [real_sub] using approx_ok he
  | eq i j =>
    rw [GateTest]
    apply oneTest h
    intro _ t _ he
    change approx (circ ((P i).W.f t) - circ ((P j).W.f t)) = true at he
    simpa only [real_sub] using approx_ok he
  | add i j l =>
    rw [GateTest]
    apply oneTest h
    intro _ t _ he
    change approx (circ ((P l).W.f t) - (circ ((P i).W.f t) + circ ((P j).W.f t))) = true at he
    simpa only [real_sub,real_add] using approx_ok he
  | mul i j l =>
    exact ⟨_,_,mult_ok (P u) (P i) (P j) (P l) Q h⟩

variable [Fintype α] (C : List (Gate α)) (Q : Fin C.length → Corr M)

theorem check_tests (h : rate (check u P C Q) ≤ ξ) (hs : ξ < 1) :
    (∀ i, WireTest ξ (P i).read) ∧ UnitTest ξ (P u).read ∧
    ∀ g ∈ C, GateTest ξ u (fun i => (P i).read) g := by
  refine ⟨?_,unit_ok' _ (subrate h ?_) hs,?_⟩
  · intro i
    apply wire_ok _ _ hs
    refine subrate h ?_
    intro z hz
    have he : decide (∀ j, regTest (P j) z = true) = true := allB_spec hz (by simp)
    exact of_decide_eq_true he i
  · intro z hz
    exact allB_spec hz (by simp)
  · intro g hg
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
    apply gate_ok u P (Q j)
    refine subrate h ?_
    intro z hz
    have he : decide (∀ j, gateTest u P (Q j) (C.get j) z = true) = true :=
      allB_spec hz (by simp)
    exact of_decide_eq_true he j

theorem rational (h : rate (check u P C Q) ≤ 1/10^16) :
    ∃ r, Registers.Solves C r ∧ ∀ i, (r i : ℝ) = 1024 * (P i).read.w := by
  obtain ⟨hw,hu,hg⟩ := check_tests u P C Q h (by norm_num)
  exact (show Tests (1/10^16) C u (fun i => (P i).read) from
    ⟨by norm_num,ExternalFit.q_small le_rfl,hw,hu,hg⟩).solves

end LinearTest.Run
