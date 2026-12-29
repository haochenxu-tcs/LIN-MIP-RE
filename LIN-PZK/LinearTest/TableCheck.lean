import LinearTest.TableCells
import LinearTest.RunCircuit

/-! # Every gate observation comes from a common root -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset Run
open scoped Classical BigOperators

variable {M : ℕ} {α : Type}

def splitRoot (M : ℕ) : (Fin 8 → ZMod M) ≃ Root M M × Root M M where
  toFun z := (root z, ((z 4,z 5),(z 6,z 7)))
  invFun p := ![p.1.1.1,p.1.1.2,p.1.2.1,p.1.2.2,p.2.1.1,p.2.1.2,p.2.2.1,p.2.2.2]
  left_inv z := by funext k; fin_cases k <;> rfl
  right_inv p := by rfl

theorem marginal [NeZero M] (f : Root M M → Bool) :
    ChartsRecovery.rate (fun z => f (root z) = true) = Run.rate f := by
  rw [rate_expect,Run.rate]
  let g (p : Root M M × Root M M) := Probe.bad (f p.1 = true)
  have he : (𝔼 z, g (splitRoot M z)) = 𝔼 p, g p := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
      Equiv.sum_comp (splitRoot M),Fintype.card_congr (splitRoot M)]
  refine Eq.trans ?_ (he.trans ?_)
  · rfl
  · rw [mean_pair]
    simp only [g,Fintype.expect_const]

variable (u : α) (P : α → Bundle M) (C : List (Registers.Gate α)) (Q : Fin C.length → Bundle M)

theorem gate_observe (q : Bundle M) (z : Fin 8 → ZMod M) (g : Registers.Gate α) :
    gateTest u (fun i => snapshot (observe (P i) z)) (snapshot (observe q z)).B g
      ((0,0),(0,0)) = gateTest u (fun i => reg (P i)) (reg q).B g (root z) := by
  cases g with
  | mul i j h => exact mult_observe (P u) (P i) (P j) (P h) q z
  | _ => simp [gateTest,snapshot,reg,observe,root,shift,second_eq,select]

variable [Fintype α]

def testAt (A : α → Window) (T : Fin C.length → Window) : Bool :=
  check u (fun i => snapshot (A i)) C (fun j => (snapshot (T j)).B) ((0,0),(0,0))

theorem check_observe (z : Fin 8 → ZMod M) :
    testAt u C (fun i => observe (P i) z) (fun j => observe (Q j) z) =
      check u (fun i => reg (P i)) C (fun j => (reg (Q j)).B) (root z) := by
  simp only [testAt,check,reg_observe,unit_observe,gate_observe]

theorem root_law [NeZero M] :
    ChartsRecovery.rate (fun z => testAt u C (fun i => observe (P i) z)
      (fun j => observe (Q j) z) = true) =
    Run.rate (check u (fun i => reg (P i)) C (fun j => (reg (Q j)).B)) := by
  simp_rw [check_observe]
  exact marginal _

end LinearTest.Table8
