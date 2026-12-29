import Advance.StackMachine

/-! # Primitive recursive simulation from the finite transition table -/
namespace LinearTest.PolyStack
open Primrec

theorem budget_pr (C D : ℕ) : Primrec (budget C D) := by
  have hp (d : ℕ) : Primrec (fun n : ℕ => n ^ d) := by
    induction d with
    | zero => simpa only [pow_zero] using (Primrec.const (α:=ℕ) 1)
    | succ d ih => simpa only [pow_succ] using nat_mul.comp ih .id
  exact nat_mul.comp (const C) ((hp D).comp (nat_add.comp list_length (const 1)))

theorem lowBits_pr : Primrec₂ lowBits := Flat.bitsList_pr.swap

namespace Machine
variable (M : Machine)

theorem load_pr (C D : ℕ) :
    Primrec (fun u : Input => M.load (budget C D u.1) u) := by
  apply fin_curry.mpr
  apply Primrec₂.swap
  apply fin_curry₁.mpr
  intro i
  by_cases h : i.val = 0
  · simp only [load,if_pos h]
    exact fst
  have hn := (budget_pr C D).comp (fst (α:=Word) (β:=ℕ × ℕ))
  by_cases h₁ : i.val = 1
  · simp only [load,if_neg h,if_pos h₁]
    exact lowBits_pr.comp hn (fst.comp snd)
  by_cases h₂ : i.val = 2
  · simp only [load,if_neg h,if_neg h₁,if_pos h₂]
    exact lowBits_pr.comp hn (snd.comp snd)
  · simp only [load,if_neg h,if_neg h₁,if_neg h₂]
    exact const []

theorem start_pr (C D : ℕ) :
    Primrec (fun u : Input => M.start (budget C D u.1) u) :=
  (const M.initial).pair ((M.load_pr C D).pair (const []))

theorem see_pr : Primrec M.see := by
  refine fst.pair ?_
  apply fin_curry.mpr
  exact (list_head?.comp (fin_app.comp (fst.comp (snd.comp fst)) snd)).to₂

theorem step_pr : Primrec M.step := by
  have h := (dom_fintype M.table).comp M.see_pr
  refine (fst.comp h).pair (Primrec.pair ?_ (list_append.comp (snd.comp (snd.comp h))
    (snd.comp snd)))
  apply fin_curry.mpr
  have hp := (fst.comp (snd.comp h))
  exact (list_append.comp (fin_app.comp (hp.comp fst) snd)
    (list_tail.comp (fin_app.comp (fst.comp (snd.comp fst)) snd))).to₂

theorem execute_pr (C D : ℕ) :
    Primrec (fun u : Input => M.execute (budget C D u.1) u) :=
  nat_iterate (h:=fun _ => M.step) ((budget_pr C D).comp fst)
    (M.start_pr C D) (M.step_pr.comp snd).to₂

theorem output_pr : Primrec M.output :=
  list_map (g:=fun _ => Fin.val) (list_reverse.comp (snd.comp snd)) (fin_val.comp snd).to₂

theorem run_pr (C D : ℕ) :
    Primrec (fun u : Input => M.run C D u.1 u.2.1 u.2.2) :=
  M.output_pr.comp (M.execute_pr C D)

end Machine

theorem Computes.pr {f : List Bool → ℕ → ℕ → List ℕ} (h : Computes f) :
    Primrec (fun z : List Bool × ℕ × ℕ => f z.1 z.2.1 z.2.2) := by
  obtain ⟨M,C,D,hM⟩ := h
  exact (M.run_pr C D).of_eq fun z => hM z.1 z.2.1 z.2.2

end LinearTest.PolyStack
