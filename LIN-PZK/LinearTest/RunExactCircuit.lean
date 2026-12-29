import LinearTest.RunGrid
import LinearTest.RunExactWire

/-! # A single collection of correction tables for all gate occurrences -/
noncomputable section
namespace LinearTest.Run
open Registers (Gate)
open HonestGate (GridTests)
open GateFit

variable {M : ℕ} [NeZero M] {α : Type} {u : α} {C : List (Gate α)}
    {P : α → Register M}

theorem exact_gate (h : GridTests C u (fun i => (P i).read)) (g : Gate α) (hg : g ∈ C) :
    ∃ Q : Corr M, ∀ z, gateTest u P Q g z := by
  have ht := h.tests.gate g hg
  cases g with
  | zero i =>
    rw [GateTest] at ht
    refine ⟨(P u).B,fun z => ?_⟩
    exact approx_of (x := circ ((P i).W.f z.2.1)) (z1 ht z.2.1)
  | one i =>
    rw [GateTest] at ht
    refine ⟨(P u).B,fun z => ?_⟩
    simp only [gateTest]
    apply approx_of
    rw [real_sub]
    exact z1 ht z.2.1
  | eq i j =>
    rw [GateTest] at ht
    refine ⟨(P u).B,fun z => ?_⟩
    simp only [gateTest]
    apply approx_of
    rw [real_sub]
    exact z1 ht z.2.1
  | add i j k =>
    rw [GateTest] at ht
    refine ⟨(P u).B,fun z => ?_⟩
    simp only [gateTest]
    apply approx_of
    rw [real_sub,real_add]
    exact z1 ht z.2.1
  | mul i j k =>
    obtain ⟨B,Q,hQ,hp⟩ := h.products i j k hg
    have hb := reports_eq (h.tests.wire u) (h.tests.wire i) hp.rounded
    refine ⟨encCorr Q,fun z => ?_⟩
    apply exact_mult
    rw [corr_rt hQ,← hb]
    exact hp

theorem exact_check [Fintype α] (h : GridTests C u (fun i => (P i).read)) :
    ∃ Q, ∀ z, check u P C Q z := by
  choose Q hQ using fun j : Fin C.length => exact_gate h _ (List.get_mem C j)
  refine ⟨Q,fun z => ?_⟩
  simp only [check,allB,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true,and_true,decide_eq_true_eq]
  exact ⟨fun i => exact_wire _ (h.tests.wire i) z,exact_unit _ h.tests.unit z,fun j => hQ j z⟩

theorem exact_encoded [Fintype α] {T : α → GateFit.Wire M} (h : GridTests C u T) :
    ∃ Q, ∀ z, check u (fun i => encReg (T i)) C Q z := by
  apply exact_check
  have he : (fun i => (encReg (T i)).read) = T := funext fun i => reg_rt (h.wires i)
  rwa [he]

end LinearTest.Run
