import Protocol
import Lookup

/-!
# Running the verifier and the simulator on numerical public names

These routines use the source row oracle and a fixed expression table.
They have no access to the abstract equivalences witnessing the indexing.
We prove agreement with the public questions, the grading predicate and
the joint simulation on arbitrary question pairs.
-/

namespace PZK.Runtime
open LinearTest LinearTest.Game PZK.Binary PZK.Simulation
open scoped BigOperators

section Routines
variable (T : Table) (G : LCS) (h : ArityFour G)

/-- The lower eight bits of j are the slot, the other bits the source tape.
The integer i selects a valid port of the resulting row. -/
def questions (j i : ℕ) : ℕ × ℕ :=
  let r := (nameSearch T G h j).1
  (r, (portSearch T G h r i).1)

/-- Two fresh incidence bits, ignored in a singleton. -/
def ask (j : ℕ) (a : Fin 4) : ℕ × ℕ :=
  let r := (nameSearch T G h j).1
  questions T G h j (if (readRow T G h r).single then 0 else a.val)

/-- Valid Alice answers have exactly as many bits as there are ports. -/
def grade (r i : ℕ) (a : List Bool) (b : Bool) : Bool :=
  (decide ((a.map Bool.toNat).sum % 2 = 1) == (readRow T G h r).rhs) &&
    ((a[i]?.getD false) == b)

def emit (n : ℕ) (t : Bool) (ports : ℕ → ℕ) (u : ℕ) (c : Coins) : List Bool × Bool :=
  let hit (i : Fin n) := decide (ports i.val = u)
  let a : Fin n → Bool := alice t c
  (List.ofFn a, if ∃ i, hit i = true then decide (∃ i, hit i = true ∧ a i = true)
    else c.2.2)

/-- Numerical identifiers supplied in either order can be simulated from
just the name of the row and the name of the variable. -/
def simulateNames (r u : ℕ) (c : Coins) : List Bool × Bool :=
  let R := readRow T G h r
  emit (if R.single then 1 else 4) R.rhs (fun i => (portSearch T G h r i).1) u c

end Routines

variable {F : Family} (P : Indexed F) (x : Word)

/-- The source tape that the indexing witness couples to the simulated tape.
This name occurs only in the correctness proof. -/
noncomputable def sampled (t : Fin (P.sampler x).tape → Bool) :=
  (F x).draw ((P.same x).e (t,PUnit.unit)).1

theorem selected (t : Fin (P.sampler x).tape → Bool) :
    (nameSearch P.table (P.base x) (P.width x) (Flat.bitsEquiv _ t).val).1 =
      ((P.public x).row (sampled P x t)).val :=
  (nameSearch_draw (P.compile x) t).trans (congrArg Fin.val ((P.public x).draw t).symm)

theorem column (r : Fin (F x).rows) (i : Fin ((F x).arity r)) :
    (portSearch P.table (P.base x) (P.width x) ((P.public x).row r).val i.val).1 =
      ((P.public x).col ((F x).port r i)).val :=
  (portSearch_port (P.compile x) ((P.public x).row r)
    (Fin.cast ((P.public x).arity r) i)).trans (congrArg Fin.val ((P.public x).port r i).symm)

theorem arity (r : Fin (F x).rows) :
    (if (readRow P.table (P.base x) (P.width x) ((P.public x).row r).val).single
     then 1 else 4) = (F x).arity r := by
  rw [← (P.compile x).single]
  exact ((P.public x).arity r).symm

theorem rhs (r : Fin (F x).rows) :
    (readRow P.table (P.base x) (P.width x) ((P.public x).row r).val).rhs = (F x).rhs r := by
  rw [← (P.compile x).rhs]
  exact ((P.public x).rhs r).symm

theorem questions_correct (t : Fin (P.sampler x).tape → Bool)
    (i : Fin ((F x).arity (sampled P x t))) :
    questions P.table (P.base x) (P.width x) (Flat.bitsEquiv _ t).val i.val =
      (((P.public x).row (sampled P x t)).val,
       ((P.public x).col ((F x).port (sampled P x t) i)).val) := by
  simp only [questions, selected, column]

private theorem uniform_port (n : ℕ) (b : Bool) (hb : (if b then 1 else 4) = n)
    (f : ℕ → ℝ) :
    (𝔼 a : Fin 4, f (if b then 0 else a.val)) = (𝔼 i : Fin n, f i.val) := by
  subst n
  cases b
  · rfl
  · change (𝔼 _a : Fin 4, f 0) = (𝔼 i : Fin 1, f i.val)
    have hz : (fun i : Fin 1 => f i.val) = fun _ => f 0 :=
      funext fun i => congrArg f (show i.val = 0 by omega)
    rw [hz, Fintype.expect_const, Fintype.expect_const]

/-- Conditional on the row tape, the variable is uniform on its ports. -/
theorem ask_correct (t : Fin (P.sampler x).tape → Bool) (f : ℕ × ℕ → ℝ) :
    (𝔼 a, f (ask P.table (P.base x) (P.width x) (Flat.bitsEquiv _ t).val a)) =
      (𝔼 i, f (((P.public x).row (sampled P x t)).val,
        ((P.public x).col ((F x).port (sampled P x t) i)).val)) := by
  simp only [ask, selected]
  refine (uniform_port _ _ (arity P x (sampled P x t))
    (fun i => f (questions P.table (P.base x) (P.width x) (Flat.bitsEquiv _ t).val i))).trans ?_
  exact Finset.expect_congr rfl fun i _ => congrArg f (questions_correct P x t i)

theorem grade_correct (r : Fin (F x).rows) (i : Fin ((F x).arity r))
    (a : Answer (F x) r) (b : Bool) :
    grade P.table (P.base x) (P.width x) ((P.public x).row r).val i.val (List.ofFn a) b =
      accepts (G:=F x) r i a b := by
  simp [grade,rhs,List.map_ofFn,List.sum_ofFn,accepts,Game.parity,i.isLt,Function.comp_def]

/-- Pointwise correctness on *every* pair, for each fixed three-bit tape. -/
theorem simulate_correct (w : OneFour F) (h : ∀ x, ArityFour (F x))
    (r : Fin (F x).rows) (u : Fin (F x).vars) (c : Simulator.three.Seed x) :
    let y := Simulator.three.answer (.indexed P w) h x r u c
    simulateNames P.table (P.base x) (P.width x)
      ((P.public x).row r).val ((P.public x).col u).val c.2 = (List.ofFn y.1, y.2) := by
  simp only [simulateNames, arity, rhs]
  simp only [emit, column]
  rfl

/-- The certified scan bound also applies to the entire indexed interface,
without assuming the stronger communication bound (198). -/
theorem search_polynomial :
    ∃ C D : ℕ, ∀ y, totalSearch P.table (P.base y) (P.width y) ≤ C * (y.length+1)^D := by
  obtain ⟨C,D,h⟩ := P.poly
  exact search_cost_of_tapes P.uniform ⟨C,D,fun y => by rw [← (P.compile y).tape]; exact h y⟩
    P.table P.width

end PZK.Runtime
