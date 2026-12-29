import TapeRecordsCost
import Run
import Completeness

/-!
# Physical questions, grading and simulation from tape records

Neither the verifier nor the simulator uses the coupling, abstract LCS,
or a numerical encoding of the input alphabets. The questions are a row
tape and a tape-port pair. The simulator executes the record at the public
row and compares at most four public port numbers with Bob's question.
-/

set_option maxHeartbeats 650000
namespace PZK.TapeRecord

open LinearTest Game Parity Finset
open scoped BigOperators

variable {R V : Type} [DecidableEq R] [DecidableEq V] {t : ℕ}
    (s : Bits t → TapeRecord R V)

def ask (j : ℕ) (a : Fin 4) : ℕ × ℕ :=
  let r := draw s j
  (r, port s r (if (execute s r).single then 0 else a.val))

def grade (r i : ℕ) (a : List Bool) (b : Bool) : Bool :=
  (decide ((a.map Bool.toNat).sum % 2 = 1) == (execute s r).rhs) &&
    ((a[i]?.getD false) == b)

def simulate (r u : ℕ) (c : Simulation.Coins) : List Bool × Bool :=
  let row := execute s r
  Runtime.emit (if row.single then 1 else 4) row.rhs (port s r) u c

/-- A semantic witness relating public names to all legal pairs of questions.
Only the typed source sampler is an input to the three operations above. -/
structure Public (U : LCS) (z : Fin U.vars) where
  row : Fin U.rows → Fin (2^(t+8))
  col : Fin U.vars → Fin (4*2^(t+8))
  row_inj : Function.Injective row
  col_inj : Function.Injective col
  e : Bits (t+8) ≃ Bits U.tape
  draw_eq : ∀ x, draw s (Flat.bitsEquiv _ x).val = (row (U.draw (e x))).val
  port_eq : ∀ r i, port s (row r).val i.val = (col (U.port r i)).val
  arity_eq : ∀ r, (if (execute s (row r).val).single then 1 else 4) = U.arity r
  rhs_eq : ∀ r, (execute s (row r).val).rhs = U.rhs r
  pin : ∀ r, ∃ i, U.port r i = z
  padding : ∀ r (i : Fin (U.arity r)), U.port r i = z →
    ∀ c : Simulation.Coins, Simulation.alice (U.rhs r) c i = false

namespace Public
variable {s} {U : LCS} {z : Fin U.vars} (E : Public s U z)

private theorem uniform (n : ℕ) (b : Bool) (hb : (if b then 1 else 4) = n)
    (f : ℕ → ℝ) :
    (𝔼 a : Fin 4, f (if b then 0 else a.val)) = (𝔼 i : Fin n, f i.val) := by
  subst n
  cases b
  · rfl
  · change (𝔼 _a : Fin 4, f 0) = (𝔼 i : Fin 1, f i.val)
    have hz : (fun i : Fin 1 => f i.val) = fun _ => f 0 :=
      funext fun i => congrArg f (show i.val = 0 by omega)
    rw [hz,Fintype.expect_const,Fintype.expect_const]

theorem ask_correct (x : Bits (t+8)) (f : ℕ × ℕ → ℝ) :
    (𝔼 a, f (ask s (Flat.bitsEquiv _ x).val a)) =
      𝔼 i, f ((E.row (U.draw (E.e x))).val, (E.col (U.port (U.draw (E.e x)) i)).val) := by
  let r := U.draw (E.e x)
  simp only [ask,E.draw_eq]
  refine (uniform _ _ (E.arity_eq r)
    (fun i => f ((E.row r).val,port s (E.row r).val i))).trans ?_
  exact expect_congr rfl fun i _ => by rw [E.port_eq]

theorem ask_law (f : ℕ × ℕ → ℝ) :
    (𝔼 x : Bits (t+8), 𝔼 a, f (ask s (Flat.bitsEquiv _ x).val a)) =
      𝔼 y, 𝔼 i, f ((E.row (U.draw y)).val, (E.col (U.port (U.draw y) i)).val) :=
  Fintype.expect_equiv E.e _ _ (fun x => E.ask_correct x f)

theorem grade_correct (r : Fin U.rows) (i : Fin (U.arity r)) (a : Answer U r) (b : Bool) :
    grade s (E.row r).val i.val (List.ofFn a) b = accepts (G:=U) r i a b := by
  simp [grade,E.rhs_eq,List.map_ofFn,List.sum_ofFn,accepts,Game.parity,i.isLt,Function.comp_def]

theorem simulate_correct (r : Fin U.rows) (u : Fin U.vars) (c : Simulation.Coins) :
    let y := rule U z r u c
    simulate s (E.row r).val (E.col u).val c = (List.ofFn y.1,y.2) := by
  simp only [simulate,E.arity_eq,E.rhs_eq]
  simp only [Runtime.emit,E.port_eq,Fin.val_inj,E.col_inj.eq_iff,decide_eq_true_eq,
    rule,Simulation.simulate]
  by_cases hu : u = z
  · subst u
    rw [if_pos (E.pin r),if_pos rfl]
    have hn : ¬ ∃ i, U.port r i = z ∧ Simulation.alice (U.rhs r) c i = true := by
      rintro ⟨i,hi,h⟩
      rw [E.padding r i hi c] at h
      contradiction
    simp [hn]
  · rw [if_neg hu]

theorem exact {T : Strategy U} (h : Exact T (rule U z))
    (r : Fin U.rows) (u : Fin U.vars) (a : Answer U r) (b : Bool) :
    born T.state (T.alice r) (T.bob u) a b =
      𝔼 c, if simulate s (E.row r).val (E.col u).val c = (List.ofFn a,b) then (1:ℝ) else 0 := by
  rw [h]
  exact expect_congr rfl fun c _ => by
    simp only [E.simulate_correct,Prod.mk.injEq,List.ofFn_injective.eq_iff,Prod.ext_iff]

theorem lengths (r : Fin U.rows) (u : Fin U.vars) :
    (E.row r).val < 2^(t+8) ∧ (E.col u).val < 2^(t+10) := by
  refine ⟨(E.row r).isLt,?_⟩
  exact (E.col u).isLt.trans_eq (by
    rw [show t+10=t+8+2 by omega,pow_add _ (t+8),mul_comm]
    rfl)

end Public

section Correct
variable {s} {G : LCS} (m : Models s G)

private theorem shape_pin {n : ℕ} {X H : Type} {ℓ : X → H → Bool} {z : X}
    {p : Fin n → X} {b : Bool} (hs : Simulation.Shape ℓ z p b) : ∃ i, p i = z := by
  cases hs with
  | pin _ he => exact ⟨0,he⟩
  | triple _ _ _ he => exact ⟨3,he⟩

private theorem public_of_names (U : LCS) (z : Fin U.vars)
    (d : SameDraw (descriptorSampler m.game).game U PUnit PUnit)
    (E : PublicNames _ _ d)
    (hp : ∀ r, ∃ i, U.port r i = z)
    (hz : ∀ r (i : Fin (U.arity r)), U.port r i = z →
      ∀ c : Simulation.Coins, Simulation.alice (U.rhs r) c i = false) :
    Nonempty (Public s U z) := by
  let e := ((Equiv.prodPUnit _).symm.trans d.e).trans (Equiv.prodPUnit _)
  refine ⟨⟨E.row,E.col,E.row_inj,E.col_inj,e,?_,?_,?_,?_,hp,hz⟩⟩
  · exact fun x => (m.draw_tape x).trans (congrArg Fin.val (E.draw x).symm)
  · exact fun r i => (m.port_public (E.row r) (Fin.cast (E.arity r) i)).trans
      (congrArg Fin.val (E.port r i).symm)
  · intro r
    rw [m.execute_eq,← (descriptor_compiled m.game m.four).single]
    exact (E.arity r).symm
  · intro r
    rw [m.execute_eq,← (descriptor_compiled m.game m.four).rhs]
    exact (E.rhs r).symm

theorem Models.public : Nonempty (Public s (Blocks.game m.game m.four) (Blocks.pin m.game)) := by
  obtain ⟨d⟩ := descriptor_sameDraw m.game m.four
  obtain ⟨E⟩ := public_names _ _ d (Blocks.game_surj m.game m.four)
    (Blocks.game_covered m.game m.four)
  exact public_of_names m _ _ d E (fun r => shape_pin (Blocks.shape m.game m.four r))
    (fun r i hi c => Simulation.alice_pad (Blocks.shape m.game m.four r) c i hi)

end Correct
end PZK.TapeRecord
