import StrictTables
import PTConvert

/-!
# Compiling resampling and local conversion to stacks

We reuse the definitions of the underlying test engine and its semantic
equations from PTConvert. The derivations of computability in this file
use only Strict.PT and hence the binary register implementation.
-/
noncomputable section
namespace Strict
open Fast (Env Small SameArg)
open LinearTest LinearTest.Parity LinearTest.Time LinearTest.Time.Encode
open PZK
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option Elab.async false
attribute [local instance] LinearTest.Time.Encode.finite_box

namespace Engine
variable {A : Type} [Fintype A] {p n L : ℕ} [Fact p.Prime] (D : Fast.Engine A p n L)

/-- These three requirements refer only to the uncompressed generator. -/
structure Ready : Prop where
  tape : ∀ e : Env, PT e (fun x => D.t (e.word x))
  count : ∀ e : Env, Small e (fun x => 2 ^ D.t (e.word x))
  raw : ∀ (e : Env) {j k : e.X → ℕ}, PT e j → PT e k →
    PT e (fun x => Time.Runtime.pack n L (translate (D.project (e.word x) (k x))
      (D.v (e.word x) (TapeRecord.coins _ (j x)))))

namespace Ready
variable {D} (h : Ready D)
include h

theorem smallTape (e : Env) : Small e (fun x => D.t (e.word x)) :=
  (h.count e).below fun _ => (Nat.lt_two_pow_self).le

theorem smallDepth (e : Env) : Small e (fun x => D.depth (e.word x)) :=
  (((h.smallTape e).add (.const 1)).add (.const (slots p))).add (.const 1)

theorem ptDepth (e : Env) : PT e (fun x => D.depth (e.word x)) :=
  (((h.tape e).add (.const 1)).add (.const (slots p))).add (.const 1)

theorem ptRow (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => D.rawRow (e.word x) (j x)) := by
  let m := fun x => D.depth (e.word x)
  exact PT.tabulate m (f := fun x k =>
      Time.Runtime.pack n L (translate (D.pr (e.word x) k)
        (D.v (e.word x) (TapeRecord.coins _ (j x)))))
    (h.ptDepth e) (h.smallDepth e) (h.raw _ (hj.up m) (PT.index e m))

theorem ptRows (e : Env) : PT e (fun x => D.allRows (e.word x)) := by
  let m := fun x => 2 ^ D.t (e.word x)
  have ht : PT e m := (PT.const 2).pow (h.tape e) (h.smallTape e)
  refine (PT.tabulate m (f := fun x j => D.rawRow (e.word x) j.val)
    ht (h.count e) (h.ptRow _ (PT.index e m))).congr ?_
  intro x
  rw [Fast.Engine.allRows,Fast.Encoding.rows,TestResample.table,List.map_ofFn]
  rfl

theorem ptCompressed (e : Env) : PT e (fun x => D.compressed (e.word x)) := by
  exact (h.ptRows e).bitsList.congr fun x =>
    Fast.Encoding.bits n L (D.pr (e.word x)) (Nat.succ_pos _) (D.distinct _) _ (D.bounded _)

theorem smallCompressed (e : Env) : Small e (fun x => D.compressed (e.word x)) :=
  ((h.smallTape e).add (.const 1)).below (fun _ => D.smaller _)

theorem ptCols (e : Env) : PT e (fun x => D.cols (e.word x)) :=
  ((h.ptCompressed e).add (.const (slots p))).add (.const 1)

theorem smallCols (e : Env) : Small e (fun x => D.cols (e.word x)) :=
  (h.smallDepth e).below fun _ => D.enough _

theorem ptBase (e : Env) : PT e (fun x => D.base (e.word x)) :=
  (h.ptCompressed e).add (.const (TestCost.extra p n L))

theorem ptCount (e : Env) : PT e (fun x => 2 ^ D.base (e.word x)) :=
  (PT.const 2).pow (h.ptBase e) ((h.smallCompressed e).add (.const _))

theorem ptPacked (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => List.ofFn (D.packed (e.word x) (j x))) := by
  have hd : PT e (fun x => Fast.Encoding.planes n L (D.pr (e.word x))
      (TestResample.first (D.v (e.word x)))) := by
    refine (h.ptRow e (.const 0)).congr ?_
    intro x
    have e0 (t) : TapeRecord.coins t 0 = fun _ => false :=
      funext (fun _ => Nat.zero_testBit _)
    rw [Fast.Engine.rawRow,e0]
    rfl
  have hi : PT e (fun x => (TestResample.index _ (D.seed (e.word x) (j x))).val) :=
    ((hj.div (.const 2)).mod ((PT.const 2).pow (h.ptCompressed e)
      (h.smallCompressed e))).congr fun _ => (D.seed_index _ _).symm
  exact ((h.ptRows e).resample hd hi).congr fun _ =>
    Fast.Encoding.lookup n L (D.pr _) (Nat.succ_pos _) (D.distinct _) _ (D.bounded _) _

theorem ptFields (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => (D.fields (e.word x) (j x)).2) := by
  have hm := h.ptCols e
  let b := WordGame.bits (cap p n L)
  exact PT.pair (PT.tuple (f := fun x => (D.fields (e.word x) (j x)).2.1)
      (fun i => hj.testBit (hm.add (.const i.val))))
    ((hj.testBit (hm.add (.const b))).pair (hj.testBit ((hm.add (.const b)).add (.const 1))))

theorem ptFeedAt (e : Env) {j : e.X → ℕ} (hj : PT e j)
    {k : ∀ x, Fin (D.cols (e.word x))} (hk : PT e (fun x => (k x).val)) :
    PT e (fun x => D.prepared (e.word x) (j x) (k x)) := by
  have hh : PT e (fun x i => (j x).testBit (D.compressed (e.word x) + (i : Fin (slots p)).val + 1)) :=
    PT.tuple fun i => hj.testBit (((h.ptCompressed e).add (.const i.val)).add (.const 1))
  have hb := (h.ptPacked e hj).ofFn (i := fun x =>
    Fin.castLE (D.enough (e.word x)) (k x)) hk
  exact ((hj.testBit hk).pair ((hj.testBit (.const 0)).pair
    (hh.pair ((PT.const D.signal).pair (hb.pair (h.ptFields e hj)))))).congr
    fun _ => (D.prepared_eq _ _ _).symm

theorem ptFeed (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => List.ofFn (D.prepared (e.word x) (j x))) := by
  let m := fun x => D.cols (e.word x)
  exact PT.tabulate m (f := fun x => D.prepared (e.word x) (j x))
    (h.ptCols e) (h.smallCols e)
    (h.ptFeedAt (idx e m) (hj.up m) (k := fun y => y.2) (PT.index e m))

/-- The result of the finite-state column program is identical to
the contents of the oracle buffer used by the original sampler. -/
theorem ptAnswers (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => List.ofFn (D.answers (e.word x) (j x))) := by
  refine (PT.columns (conversion p A n L (WordGame.bits (cap p n L)))
    (n := fun x => D.cols (e.word x)) (f := fun x => D.prepared (e.word x) (j x))
    (h.ptFeed e hj)).congr ?_
  intro x
  rw [Fast.Engine.answers,Time.Encode.output,Program.execute_spec]
  exact congrArg List.ofFn (Program.buffer_eq _).symm

theorem ptSingle (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => (D.records (e.word x) (TapeRecord.coins _ (j x))).single) :=
  ((h.ptAnswers e hj).ofFn (i := fun _ => ⟨0,Nat.succ_pos _⟩) (.const 0)).table Prod.fst

theorem ptRhs (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => (D.records (e.word x) (TapeRecord.coins _ (j x))).rhs) :=
  ((h.ptAnswers e hj).ofFn (i := fun _ => ⟨0,Nat.succ_pos _⟩) (.const 0)).table
    (fun a => a.2.1)

omit [Fintype A] h in
private theorem ptCol {e : Env} {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => TapeRecord.col (j x)) := by
  have hk := hj.mod (.const 4)
  refine ((hk.eq (.const 0)).select (.const (0 : Fin 4))
    ((hk.eq (.const 1)).select (.const 1)
      ((hk.eq (.const 2)).select (.const 2) (.const 3)))).congr ?_
  intro x
  simp only [decide_eq_true_eq,TapeRecord.col]
  split_ifs <;> apply Fin.ext <;> simp <;> omega

theorem ptPortAt (e : Env) {j : e.X → ℕ} (hj : PT e j)
    {k : ∀ x, Fin (D.cols (e.word x))} (hk : PT e (fun x => (k x).val)) :
    PT e (fun x => TapeRecord.portAt (D.records (e.word x)) (j x) (k x)) :=
  (((h.ptAnswers e (hj.div (.const 4))).ofFn (i := k) hk).pair
    (ptCol hj)).table (fun z => z.1.2.2 z.2)

theorem ptPort (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => List.ofFn (TapeRecord.portAt (D.records (e.word x)) (j x))) := by
  let m := fun x => D.cols (e.word x)
  exact PT.tabulate m (f := fun x => TapeRecord.portAt (D.records (e.word x)) (j x))
    (h.ptCols e) (h.smallCols e)
    (h.ptPortAt (idx e m) (hj.up m) (k := fun y => y.2) (PT.index e m))

theorem ptSamePort (e : Env) {i j : e.X → ℕ} (hi : PT e i) (hj : PT e j) :
    PT e (fun x => decide (TapeRecord.portAt (D.records (e.word x)) (i x) =
      TapeRecord.portAt (D.records (e.word x)) (j x))) := by
  refine ((h.ptPort e hi).equal (h.ptPort e hj)).congr ?_
  intro x
  simp only [List.ofFn_injective.eq_iff]

theorem ptPrefix (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => List.ofFn (D.fields (e.word x) (j x)).1) := by
  let m := fun x => D.cols (e.word x)
  exact PT.tabulate m (f := fun x => (D.fields (e.word x) (j x)).1)
    (h.ptCols e) (h.smallCols e) ((hj.up m).testBit (PT.index e m))

/-- Singletons share their sign as their identifier. Other identifiers
contain the physical tape prefix and the slot. The prefix is compared
separately because its length depends on the word. -/
private abbrev Tag (b : ℕ) := Bool × Bool × Digits b

private def compare {b : ℕ} (a : (Tag b × Tag b) × Bool) : Bool :=
  let u := a.1.1
  let v := a.1.2
  if u.1 then
    if v.1 then decide (u.2.1 = v.2.1) else false
  else if v.1 then false else decide (a.2 = true ∧ u.2.2 = v.2.2)

omit [Fintype A] h in
private theorem compare_ok {m b : ℕ} (u v : Tag b) (r s : Bits m) :
    compare ((u,v),decide (List.ofFn r = List.ofFn s)) =
      decide ((if u.1 then .inr u.2.1 else .inl (r,u.2.2) : RowKey m b) =
        (if v.1 then .inr v.2.1 else .inl (s,v.2.2))) := by
  rcases u with ⟨a,u⟩
  rcases v with ⟨c,v⟩
  cases a <;> cases c <;> simp [compare,List.ofFn_injective.eq_iff]

theorem ptTag (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => ((D.records (e.word x) (TapeRecord.coins _ (j x))).single,
      (D.records (e.word x) (TapeRecord.coins _ (j x))).rhs,(D.fields (e.word x) (j x)).2.1)) :=
  (h.ptSingle e hj).pair ((h.ptRhs e hj).pair ((h.ptFields e hj).table Prod.fst))

theorem ptSameRow (e : Env) {i j : e.X → ℕ} (hi : PT e i) (hj : PT e j) :
    PT e (fun x => decide (TapeRecord.rowAt (D.records (e.word x)) (i x) =
      TapeRecord.rowAt (D.records (e.word x)) (j x))) := by
  have hp := (h.ptPrefix e hi).equal (h.ptPrefix e hj)
  refine ((((h.ptTag e hi).pair (h.ptTag e hj)).pair hp).table compare).congr ?_
  intro x
  exact compare_ok _ _ (D.fields (e.word x) (i x)).1 (D.fields (e.word x) (j x)).1

end Ready
end Engine

open PZK.Input PZK.Input.Index
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

set_option synthInstance.maxSize 4096
/-- Native access parameters for one fixed compiled program. -/
abbrev Native (V : PZK.Compiled.Program) := Engine.Ready (Fast.indexed V.params.fixed V.input)

namespace Native
variable {V : PZK.Compiled.Program} (h : Native V)
include h

theorem base (e : Env) : PT e (fun x => V.base (e.word x)) :=
  Engine.Ready.ptBase h e

theorem sourceN (e : Env) : PT e (fun x => 2 ^ V.base (e.word x)) :=
  Engine.Ready.ptCount h e

theorem sourceSingle (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => (V.row (e.word x) (TapeRecord.coins _ (j x))).single) := by
  refine (Engine.Ready.ptSingle h e hj).congr ?_
  intro x
  rw [V.row_eq]
  rfl

theorem sourceRhs (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => (V.row (e.word x) (TapeRecord.coins _ (j x))).rhs) := by
  refine (Engine.Ready.ptRhs h e hj).congr ?_
  intro x
  rw [V.row_eq]
  rfl

theorem sourceSameRow (e : Env) {i j : e.X → ℕ} (hi : PT e i) (hj : PT e j) :
    PT e (fun x => decide (TapeRecord.rowAt (V.row (e.word x)) (i x) =
      TapeRecord.rowAt (V.row (e.word x)) (j x))) := by
  refine (Engine.Ready.ptSameRow h e hi hj).congr ?_
  intro x
  rw [V.row_eq]
  exact decide_eq_decide.mpr Iff.rfl

theorem sourceSamePort (e : Env) {i j : e.X → ℕ} (hi : PT e i) (hj : PT e j) :
    PT e (fun x => decide (TapeRecord.portAt (V.row (e.word x)) (i x) =
      TapeRecord.portAt (V.row (e.word x)) (j x))) := by
  refine (Engine.Ready.ptSamePort h e hi hj).congr ?_
  intro x
  rw [V.row_eq]
  exact decide_eq_decide.mpr Iff.rfl

end Native
end Strict
