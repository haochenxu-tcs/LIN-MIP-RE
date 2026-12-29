import DriverScan
import Run

/-!
# Clocked programs on the communicated bit strings

The only inputs to the three routines below are their fixed program,
the input word and the named questions, coins or answers.
-/
noncomputable section
namespace PZK.Binary.Program
open LinearTest LinearTest.Game Simulation
open scoped BigOperators
variable (P : Program)

def ask (x : Word) (j : ℕ) (a : Fin 4) : ℕ × ℕ :=
  let r := P.draw x j
  (r, P.port x r (if (P.record x r).single then 0 else a.val))

def grade (x : Word) (r i : ℕ) (a : List Bool) (b : Bool) : Bool :=
  (decide ((a.map Bool.toNat).sum % 2 = 1) == (P.record x r).rhs) &&
    ((a[i]?.getD false) == b)

def simulate (x : Word) (r u : ℕ) (c : Coins) : List Bool × Bool :=
  let R := P.record x r
  Runtime.emit (if R.single then 1 else 4) R.rhs (P.port x r) u c

variable {P} {F : Family} (I : Indexed F) (H : P.Correct I.sampler) (x : Word)
include H

private theorem row_eq (t : Fin (I.sampler x).tape → Bool) :
    P.draw x (Flat.bitsEquiv _ t).val = ((I.public x).row (Runtime.sampled I x t)).val :=
  (H.row x t).trans (congrArg Fin.val ((I.public x).draw t).symm)

private theorem port_eq (r : Fin (F x).rows) (i : Fin ((F x).arity r)) :
    P.port x ((I.public x).row r).val i.val = ((I.public x).col ((F x).port r i)).val :=
  (H.col x ((I.public x).row r) (Fin.cast ((I.public x).arity r) i)).trans
    (congrArg Fin.val ((I.public x).port r i).symm)

private theorem width_eq (r : Fin (F x).rows) :
    (if (P.record x ((I.public x).row r).val).single then 1 else 4) = (F x).arity r := by
  rw [H.single]
  exact ((I.public x).arity r).symm

private theorem rhs_eq (r : Fin (F x).rows) :
    (P.record x ((I.public x).row r).val).rhs = (F x).rhs r := by
  rw [H.rhs]
  exact ((I.public x).rhs r).symm

theorem ask_correct (t : Fin (I.sampler x).tape → Bool) (f : ℕ × ℕ → ℝ) :
    (𝔼 a, f (P.ask x (Flat.bitsEquiv _ t).val a)) =
      (𝔼 i, f (((I.public x).row (Runtime.sampled I x t)).val,
        ((I.public x).col ((F x).port (Runtime.sampled I x t) i)).val)) := by
  refine Eq.trans ?_ (Runtime.ask_correct I x t f)
  refine Finset.expect_congr rfl fun a _ => ?_
  simp only [ask,row_eq I H, Runtime.ask,Runtime.questions,Runtime.selected,H.single,
    ← (I.compile x).single]
  let r := (I.public x).row (Runtime.sampled I x t)
  let n := if (I.sampler x).single r.val then 0 else a.val
  have hn : n < (I.sampler x).game.arity r := by
    change n < (if (I.sampler x).single r.val then 1 else 4)
    unfold n
    split <;> omega
  have eq := (H.col x r ⟨n,hn⟩).trans (portSearch_port (I.compile x) r ⟨n,hn⟩).symm
  exact congrArg (fun u => f (r.val,u)) eq

theorem grade_correct (r : Fin (F x).rows) (i : Fin ((F x).arity r))
    (a : Answer (F x) r) (b : Bool) :
    P.grade x ((I.public x).row r).val i.val (List.ofFn a) b = accepts (G:=F x) r i a b := by
  simp [grade,rhs_eq I H,List.map_ofFn,List.sum_ofFn,accepts,Game.parity,i.isLt,Function.comp_def]

theorem simulate_correct (w : OneFour F) (h : ∀ x, ArityFour (F x))
    (r : Fin (F x).rows) (u : Fin (F x).vars) (c : Simulator.three.Seed x) :
    let y := Simulator.three.answer (.indexed I w) h x r u c
    P.simulate x ((I.public x).row r).val ((I.public x).col u).val c.2 =
      (List.ofFn y.1, y.2) := by
  simp only [simulate,width_eq I H,rhs_eq I H]
  simp only [Runtime.emit, port_eq I H]
  rfl

end PZK.Binary.Program
