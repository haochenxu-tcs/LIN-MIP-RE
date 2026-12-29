import Quantitative
import PTRaw
import PTClock
import PTInputs

/-!
# Theorems 9.1 and 10.1

We retain the class names of the source project and use LIN91.Mixed for
its three non-simulation classes. The fixed implementations in the extra
branch of these classes all have verified bounded-program derivations.
Both statements are obtained from one threshold and one program per
language. No efficiency or completeness premise occurs in the statements.
-/
noncomputable section
namespace Fast
open LinearTest Parity Game PZK PZK.Input.Index
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option Elab.async false
local instance completeToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

theorem runs_iff {e : Env} {A : Type} {f : e.X → A} {w : e.X → ℕ} (hw : Small e w) :
    Runs e f w ↔ PT e f := by
  constructor
  · rintro ⟨_,h,_⟩
    exact h.erase
  · exact fun h => h.runs hw

theorem Runs.determined {e : Env} {A : Type} {f : e.X → A} {w : e.X → ℕ}
    (h : Runs e f w) {x y : e.X} (hw : e.word x = e.word y)
    (hi : ∀ {B : Type} (g : e.X → B), e.input g → g x = g y) : f x = f y := by
  obtain ⟨_,t,_⟩ := h
  exact t.erase.determined hw hi

variable (V : PZK.Compiled.Program)

theorem publicAccess : PublicPT V := Native.verifier (nativeAccess V)

theorem sourceAccess : FieldsPT V.source.family := Native.fields (nativeAccess V)

theorem everyClock : Clocks V := (publicAccess V).clocks

/-- Each field of the public row reader is correct at each legal name.
The position is an occurrence index, so repeated labels would be respected. -/
def RowCorrect : Prop :=
  ∀ (x : Word) (r : Fin (V.game x).rows),
    let a := Physical.data V x ((V.namesAt x).row r).val
    (if a.1 then 1 else 4) = (V.game x).arity r ∧
    a.2.1 = (V.game x).rhs r ∧
    ∀ i : Fin ((V.game x).arity r),
      a.2.2 (Fin.castLE (V.uniform.width x r) i) =
        ((V.namesAt x).col ((V.game x).port r i)).val

private theorem readFields {R S : Type} [DecidableEq R] [DecidableEq S]
    {t : ℕ} {s : Bits t → TapeRecord R S} {G : LCS} {z : Fin G.vars}
    (D : TapeRecord.Public s G z) (r : Fin G.rows) (h : G.arity r ≤ 4) :
    let a := TapeRecord.execute s (D.row r).val
    (if a.single then 1 else 4) = G.arity r ∧ a.rhs = G.rhs r ∧
      ∀ i : Fin (G.arity r), TapeRecord.port s (D.row r).val (Fin.castLE h i).val =
        (D.col (G.port r i)).val :=
  ⟨D.arity_eq r,D.rhs_eq r,fun i => D.port_eq r i⟩

set_option maxHeartbeats 350000 in
theorem rowCorrect : RowCorrect V := by
  intro x r
  dsimp only [Physical.data]
  exact readFields (V.namesAt x) r (V.uniform.width x r)

/-- The implementation independently computes all questions, reads the row
data, grades the replies and simulates a pair of answers. The model witness
relating the names to the game is never treated as a program input. -/
structure Checked : Prop where
  physical : PZK.Compiled.Uniform V
  primitives : FieldsPT V.source.family
  publicProgram : PublicPT V
  clocks : Clocks V
  reads : RowCorrect V

theorem checked : Checked V := ⟨V.uniform,sourceAccess V,publicAccess V,everyClock V,rowCorrect V⟩

/-- In the old register branch the additional time requirements are redundant.
This holds at every threshold, independently of the recognition proof. -/
theorem class_certificates (s : ℝ) :
    PZK.Compiled.PZKLog s = PZK.PZKLog s ∪
      {L | ∃ W : PZK.Compiled.Program, Checked W ∧ W.Wins s L ∧ PZK.Compiled.Logarithmic W} := by
  apply congrArg (fun K : Set PZK.Language => PZK.PZKLog s ∪ K)
  ext L
  constructor
  · rintro ⟨W,_,hw,hl⟩
    exact ⟨W,checked W,hw,hl⟩
  · rintro ⟨W,h,hw,hl⟩
    exact ⟨W,h.physical,hw,hl⟩

/-- The actual answers of the classical sampler on every question pair
have the arity of the row and a single Boolean from Bob. -/
def Replies : Prop :=
  ∀ (x : Word) (r : Fin (V.game x).rows) (u : Fin (V.game x).vars)
      (c : Simulation.Coins),
    let y := V.simulate x ((V.namesAt x).row r).val ((V.namesAt x).col u).val c
    y.1.length = (V.game x).arity r ∧ y.1.length ≤ 4 ∧ [y.2].length = 1

theorem replies : Replies V := by
  intro x r u c
  dsimp only
  have hw : (V.simulate x ((V.namesAt x).row r).val ((V.namesAt x).col u).val c).1.length =
      (V.game x).arity r := by
    unfold PZK.Compiled.Program.simulate
    rw [(V.namesAt x).simulate_correct r u c]
    exact List.length_ofFn
  exact ⟨hw,hw.le.trans (V.uniform.width x r),rfl⟩

/-- A common quantitative specification. No strategy or simulator is supplied
to the implementation as an argument. -/
structure Details : Prop where
  runtime : Checked V
  arity : OneFour V.game
  support : Full V.game
  worstCase : LIN91.Costs V
  logQuestions : PZK.Compiled.Logarithmic V
  answerBits : Replies V

theorem details : Details V :=
  ⟨checked V,V.source.oneFour,V.source.full,LIN91.costs V,V.log_questions,replies V⟩

/-- A perfect strategy on a yes instance witnesses both claims. Its
distribution agrees with the same classical program on the entire product
of question sets, without a support condition on a pair. -/
def ExactWin (s : ℝ) (L : PZK.Language) : Prop :=
  (∀ x, L x → ∃ T : Strategy (V.game x), score T = 1 ∧
    ∀ r u a b, born T.state (T.alice r) (T.bob u) a b =
      𝔼 z : Simulation.Coins, if V.simulate x ((V.namesAt x).row r).val
        ((V.namesAt x).col u).val z = (List.ofFn a,b) then (1:ℝ) else 0) ∧
  (∀ x, ¬L x → value (V.game x) ≤ s)

theorem forget {s : ℝ} {L : PZK.Language} (h : ExactWin V s L) :
    LIN91.Wins V.game s L := by
  refine ⟨fun x hx => ?_,h.2⟩
  obtain ⟨T,hT,_⟩ := h.1 x hx
  exact ⟨T,hT⟩

open LIN91.Mixed (LIN LIN4 LIN4Log)

def Theorem9_1 : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧
    PZK.RE = LIN4Log s ∧ LIN4Log s = LIN4 s ∧ LIN4 s = LIN s ∧
    ∀ L ∈ PZK.RE, ∃ W : PZK.Compiled.Program, Details W ∧ LIN91.Wins W.game s L

def Theorem10_1 : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ PZK.Compiled.PZKLog s = PZK.RE ∧
    ∀ L ∈ PZK.RE, ∃ W : PZK.Compiled.Program, Details W ∧ ExactWin W s L

/-- A common threshold and a common fixed program. The dependencies
on the language are inside the quantifier over RE. -/
theorem simultaneous :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      PZK.RE = LIN4Log s ∧ LIN4Log s = LIN4 s ∧ LIN4 s = LIN s ∧
      PZK.Compiled.PZKLog s = PZK.RE ∧
      ∀ L ∈ PZK.RE, ∃ W : PZK.Compiled.Program,
        Details W ∧ LIN91.Wins W.game s L ∧ ExactWin W s L := by
  obtain ⟨s,hp,hs,lower⟩ := PZK.Compiled.sharp_lower
  have h : PZK.RE ⊆ LIN4Log s :=
    fun _ hL => LIN91.Mixed.precise_in_log (LIN91.Mixed.forget_simulation (lower _ hL))
  obtain ⟨ha,hb,hc⟩ := LIN91.Mixed.model.equalities h (LIN91.Mixed.upper hs)
  have hz : PZK.Compiled.PZKLog s = PZK.RE :=
    Set.Subset.antisymm (PZK.Compiled.upper hs)
      (fun _ hL => Or.inr (PZK.Compiled.precise_in_register (lower _ hL)))
  refine ⟨s,hp,hs,ha.symm,ha.trans hb.symm,hb.trans hc.symm,hz,fun L hL => ?_⟩
  obtain ⟨W,_,_,_,hw,_,_⟩ := lower L hL
  exact ⟨W,details W,forget W hw,hw⟩

theorem theorem_9_1 : Theorem9_1 := by
  obtain ⟨s,hp,hs,a,b,c,_,h⟩ := simultaneous
  refine ⟨s,hp,hs,a,b,c,fun L hL => ?_⟩
  obtain ⟨W,d,w,_⟩ := h L hL
  exact ⟨W,d,w⟩

theorem theorem_10_1 : Theorem10_1 := by
  obtain ⟨s,hp,hs,_,_,_,hz,h⟩ := simultaneous
  refine ⟨s,hp,hs,hz,fun L hL => ?_⟩
  obtain ⟨W,d,_,w⟩ := h L hL
  exact ⟨W,d,w⟩

/-- The threshold works also for any class that accepts these implementations
and whose other implementations have effective game descriptions. -/
theorem intermediate :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ K : Set PZK.Language,
        {L | ∃ W, Details W ∧ ExactWin W s L} ⊆ K →
        K ⊆ PZK.EffectiveClass s ∪ LIN s → K = PZK.RE := by
  obtain ⟨s,hp,hs,_,h⟩ := theorem_10_1
  refine ⟨s,hp,hs,fun _ lo hi => Set.Subset.antisymm ?_ (fun _ hL => lo (h _ hL))⟩
  exact hi.trans (Set.union_subset (PZK.effective_upper hs) (LIN91.Mixed.upper hs))

end Fast
