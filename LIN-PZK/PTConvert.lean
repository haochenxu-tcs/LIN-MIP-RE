import PZK
import PTCore
import PTView
/-!
# Resampling and conversion on finite symbols

The first enumeration uses a bound on the uncompressed width. This
removes a potential circular dependency of the name representation on
the number of distinct tests. All comparisons use complete ordered tests.
Only the prefix needed by the finite-state converter is used after the
selection.
-/

noncomputable section
namespace Fast
open LinearTest LinearTest.Parity LinearTest.Time LinearTest.Time.Encode
open PZK
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option Elab.async false

namespace Encoding

variable {I A J : Type} {n L m t : ℕ}

/-- A family of projections which separates letters also separates
lists, including every position and the list length. -/
private theorem maps {B C : Type} (j₀ : J) (f : J → B → C)
    (sep : ∀ x y, (∀ j, f j x = f j y) → x = y)
    (u v : List B) (h : ∀ j, u.map (f j) = v.map (f j)) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => have := h j₀; contradiction
  | cons a u ih =>
    cases v with
    | nil => have := h j₀; contradiction
    | cons b v =>
      have ha := sep a b (fun j => (List.cons.inj (h j)).1)
      have ht := ih v (fun j => (List.cons.inj (h j)).2)
      rw [ha,ht]

private theorem words (j₀ : J) (f : J → I → A)
    (sep : ∀ x y, (∀ j, f j x = f j y) → x = y)
    (u v : Test.W I) (h : ∀ j, word (f j) u = word (f j) v) : u = v :=
  maps j₀ (fun j => entry (f j)) (fun x y e =>
    Prod.ext (sep x.1 y.1 (fun j => congrArg Prod.fst (e j)))
      (by have h₂ := congrArg Prod.snd (e j₀); exact h₂)) u v h

theorem tests (j₀ : J) (f : J → I → A)
    (sep : ∀ x y, (∀ j, f j x = f j y) → x = y)
    (u v : Test I) (h : ∀ j, translate (f j) u = translate (f j) v) : u = v := by
  have h₀ := h j₀
  cases u <;> cases v <;> simp only [translate] at h₀ <;> try contradiction
  · exact congrArg Test.raw (words j₀ f sep _ _ (fun j => Test.raw.inj (h j)))
  · apply congrArg Test.mask
    refine maps j₀ (fun j => annotate (B := Bool) (f j)) ?_ _ _ (fun j => Test.mask.inj (h j))
    intro x y e
    exact Prod.ext (words j₀ f sep _ _ (fun j => congrArg Prod.fst (e j)))
      (by have h₂ := congrArg Prod.snd (e j₀); exact h₂)
  · exact congrArg₂ Test.second
      (words j₀ f sep _ _ (fun j => (Test.second.inj (h j)).1))
      (words j₀ f sep _ _ (fun j => (Test.second.inj (h j)).2))

variable (n L : ℕ) (f : Fin m → I → A)

def planes (a : Test I) : List (Box A n L) :=
  List.ofFn fun j => Time.Runtime.pack n L (translate (f j) a)

variable (hm : 0 < m) (sep : ∀ x y, (∀ j, f j x = f j y) → x = y)

include hm sep in
theorem faithful {u v : Test I} (hu : Test.Bounded n L u) (hv : Test.Bounded n L v)
    (h : planes n L f u = planes n L f v) : u = v := by
  apply tests ⟨0,hm⟩ f sep
  intro j
  have e := congrArg (unbox (n := n) (L := L) (I := A)) (congrFun (List.ofFn_injective h) j)
  rw [Time.Runtime.pack_eq _ (translated_bound _ _ hu),
    Time.Runtime.pack_eq _ (translated_bound _ _ hv), unbox_enclose, unbox_enclose] at e
  exact e

/-- Extend injectivity to the whole type only for applying the generic
map lemma. The second summand is never used on the actual table. -/
private def extend (a : Test I) : List (Box A n L) ⊕ Test I :=
  if Test.Bounded n L a then .inl (planes n L f a) else .inr a

include hm sep in
private theorem inj : Function.Injective (extend n L f) := by
  intro a b h
  unfold extend at h
  split_ifs at h with ha hb hb <;> try contradiction
  · exact faithful n L f hm sep ha hb (Sum.inl.inj h)
  · exact Sum.inr.inj h

variable (w : Bits t → Test I) (hw : ∀ z, Test.Bounded n L (w z))

def rows := (TestResample.table w).map (planes n L f)

include hw in
private theorem lifted :
    (rows n L f w).map (Sum.inl (β := Test I)) = (TestResample.table w).map (extend n L f) := by
  rw [rows,List.map_map]
  apply List.map_congr_left
  intro a ha
  obtain ⟨z,rfl⟩ := (TestResample.mem_table w a).mp ha
  exact (if_pos (hw z)).symm

include hm sep hw in
theorem bits [DecidableEq (List (Box A n L))] :
    ResampleList.bits (rows n L f w) = Nat.clog 2 (TestResample.m w) + 1 := by
  let i : List (Box A n L) → List (Box A n L) ⊕ Test I := Sum.inl
  have hi : Function.Injective i := fun _ _ h => Sum.inl.inj h
  rw [← ResampleList.bits_map hi]
  unfold i
  rw [lifted n L f w hw,ResampleList.bits_map (inj n L f hm sep),TestResample.bits_table]

include hm sep hw in
theorem lookup [DecidableEq (List (Box A n L))]
    (z : Bits (Nat.clog 2 (TestResample.m w) + 1)) :
    ResampleList.lookup (rows n L f w) (planes n L f (TestResample.first w))
      (TestResample.index _ z).val =
      planes n L f (TestResample.compact w z) := by
  let i : List (Box A n L) → List (Box A n L) ⊕ Test I := Sum.inl
  have hi : Function.Injective i := fun _ _ h => Sum.inl.inj h
  apply hi
  rw [← ResampleList.lookup_map hi]
  have e (a : Test I) (h : Test.Bounded n L a) : i (planes n L f a) = extend n L f a := by
    rw [extend,if_pos h]
  rw [e (TestResample.first w) (hw _),e _ (TestResample.bounded w hw z)]
  change ResampleList.lookup ((rows n L f w).map Sum.inl) _ _ = _
  rw [lifted n L f w hw,ResampleList.lookup_map (inj n L f hm sep)]
  rfl

end Encoding

/-- The native letters can vary with the input. The emitted alphabet and
the shape bounds are fixed. Projections are defined even before the
compressed tape length is known. -/
structure Engine (A : Type) (p n L : ℕ) [Fact p.Prime] where
  I : PZK.Word → Type
  t : PZK.Word → ℕ
  v : ∀ w, Bits (t w) → Test (I w)
  bounded : ∀ w z, Test.Bounded n L (v w z)
  smaller : ∀ w, Nat.clog 2 (TestResample.m (v w)) + 1 ≤ t w + 1
  project : ∀ w, ℕ → I w → A
  alphabet : ∀ w, I w ↪ Bus A (span p (Nat.clog 2 (TestResample.m (v w)) + 1))
  agree : ∀ w (k : Fin (span p (Nat.clog 2 (TestResample.m (v w)) + 1))),
    project w k.val = symbol (alphabet w) k
  mark : ∀ w, I w
  signal : A
  pinned : ∀ w k, alphabet w (mark w) k = signal

namespace Engine
variable {A : Type} {p n L : ℕ} [Fact p.Prime] (D : Engine A p n L)

def compressed (w : PZK.Word) := Nat.clog 2 (TestResample.m (D.v w)) + 1
def depth (w : PZK.Word) := span p (D.t w + 1)
def cols (w : PZK.Word) := span p (D.compressed w)
def base (w : PZK.Word) := D.compressed w + TestCost.extra p n L
def pr (w : PZK.Word) (k : Fin (D.depth w)) := D.project w k.val

theorem enough (w : PZK.Word) : D.cols w ≤ D.depth w :=
  Nat.succ_le_succ (Nat.add_le_add_right (D.smaller w) _)

theorem distinct (w : PZK.Word) (a b : D.I w)
    (h : ∀ k, D.pr w k a = D.pr w k b) : a = b := by
  apply (D.alphabet w).injective
  funext k
  have e : D.project w k.val a = D.project w k.val b := h (Fin.castLE (D.enough w) k)
  rw [D.agree] at e
  exact e

/-- These three requirements refer only to the uncompressed generator. -/
structure Ready : Prop where
  tape : ∀ e : Env, PT e (fun x => D.t (e.word x))
  count : ∀ e : Env, Small e (fun x => 2 ^ D.t (e.word x))
  raw : ∀ (e : Env) {j k : e.X → ℕ}, PT e j → PT e k →
    PT e (fun x => Time.Runtime.pack n L (translate (D.project (e.word x) (k x))
      (D.v (e.word x) (TapeRecord.coins _ (j x)))))

def allRows (w : PZK.Word) := Encoding.rows n L (D.pr w) (D.v w)
def rawRow (w : PZK.Word) (j : ℕ) :=
  Encoding.planes n L (D.pr w) (D.v w (TapeRecord.coins _ j))

namespace Ready
variable {D} (h : D.Ready)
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
  rw [allRows,Encoding.rows,TestResample.table,List.map_ofFn]
  rfl

variable [Fintype A]

theorem ptCompressed (e : Env) : PT e (fun x => D.compressed (e.word x)) := by
  letI : Finite (Box A n L) := finite_box _ _ _
  exact (h.ptRows e).bitsList.congr fun x =>
    Encoding.bits n L (D.pr (e.word x)) (Nat.succ_pos _) (D.distinct _) _ (D.bounded _)

omit [Fintype A] in
theorem smallCompressed (e : Env) : Small e (fun x => D.compressed (e.word x)) :=
  ((h.smallTape e).add (.const 1)).below (fun _ => D.smaller _)

theorem ptCols (e : Env) : PT e (fun x => D.cols (e.word x)) :=
  ((h.ptCompressed e).add (.const (slots p))).add (.const 1)

omit [Fintype A] in
theorem smallCols (e : Env) : Small e (fun x => D.cols (e.word x)) :=
  (h.smallDepth e).below fun _ => D.enough _

theorem ptBase (e : Env) : PT e (fun x => D.base (e.word x)) :=
  (h.ptCompressed e).add (.const (TestCost.extra p n L))

theorem ptCount (e : Env) : PT e (fun x => 2 ^ D.base (e.word x)) :=
  (PT.const 2).pow (h.ptBase e) ((h.smallCompressed e).add (.const _))

end Ready

def fields (w : PZK.Word) (j : ℕ) :=
  Convert.tapeEquiv p (D.compressed w) n L (TapeRecord.coins _ j)

def seed (w : PZK.Word) (j : ℕ) :=
  (separate (D.compressed w) (slots p) (D.fields w j).1).2.1

/-- The first bit is the marker branch. The next compressed segment
selects a test. Higher bits belong to the parity fields. -/
theorem seed_index (w : PZK.Word) (j : ℕ) :
    (TestResample.index _ (D.seed w j)).val = (j / 2) % 2 ^ D.compressed w := by
  let k : Fin (2 ^ D.compressed w) :=
    ⟨(j / 2) % 2 ^ D.compressed w, Nat.mod_lt _ (by positivity)⟩
  suffices TestResample.index _ (D.seed w j) = k from congrArg Fin.val this
  apply (TestResample.index _).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  change j.testBit (i.val + 1) = ((j / 2) % 2 ^ D.compressed w).testBit i.val
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two]
  simp [i.isLt]

def chosen (w : PZK.Word) (j : ℕ) := TestResample.compact (D.v w) (D.seed w j)
def packed (w : PZK.Word) (j : ℕ) (k : Fin (D.depth w)) :=
  Time.Runtime.pack n L (translate (D.pr w k) (D.chosen w j))

def prepared (w : PZK.Word) (j : ℕ) :=
  feed p (D.alphabet w) (TestResample.compact (D.v w)) (D.mark w)
    (TestResample.bounded _ (D.bounded w)) (D.fields w j)

theorem prepared_eq (w : PZK.Word) (j : ℕ) (k : Fin (D.cols w)) :
    D.prepared w j k =
      (j.testBit k.val,j.testBit 0,fun i : Fin (slots p) => j.testBit (D.compressed w + i.val + 1),
        D.signal,D.packed w j (Fin.castLE (D.enough w) k),(D.fields w j).2) := by
  have hp : D.pr w (Fin.castLE (D.enough w) k) = symbol (D.alphabet w) k := D.agree _ _
  have hb : Test.Bounded n L (D.chosen w j) :=
    TestResample.bounded _ (D.bounded w) _
  unfold prepared feed packed
  rw [hp,Time.Runtime.pack_eq _ (translated_bound _ _ hb),D.pinned]
  rfl

variable [Fintype A]

def answers (w : PZK.Word) (j : ℕ) :=
  Time.Encode.output p (D.alphabet w) (TestResample.compact (D.v w)) (D.mark w)
    (TestResample.bounded _ (D.bounded w)) (D.fields w j)

def records (w : PZK.Word) :=
  Convert.onBits p (D.alphabet w) (TestResample.compact (D.v w)) (D.mark w)
    (TestResample.bounded _ (D.bounded w))

namespace Ready
variable {D} (h : D.Ready)
include h

theorem ptPacked (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => List.ofFn (D.packed (e.word x) (j x))) := by
  letI : Finite (Box A n L) := finite_box _ _ _
  have hd : PT e (fun x => Encoding.planes n L (D.pr (e.word x))
      (TestResample.first (D.v (e.word x)))) := by
    refine (h.ptRow e (.const 0)).congr ?_
    intro x
    have e0 (t) : TapeRecord.coins t 0 = fun _ => false :=
      funext (fun _ => Nat.zero_testBit _)
    rw [rawRow,e0]
    rfl
  have hi : PT e (fun x => (TestResample.index _ (D.seed (e.word x) (j x))).val) :=
    ((hj.div (.const 2)).mod ((PT.const 2).pow (h.ptCompressed e)
      (h.smallCompressed e))).congr fun _ => (D.seed_index _ _).symm
  exact ((h.ptRows e).resample hd hi).congr fun _ =>
    Encoding.lookup n L (D.pr _) (Nat.succ_pos _) (D.distinct _) _ (D.bounded _) _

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
    (h.ptFeedAt (e.idx m) (hj.up m) (k := fun y => y.2) (PT.index e m))

/-- The result of the finite-state column program is identical to
the contents of the oracle buffer used by the original sampler. -/
theorem ptAnswers (e : Env) {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => List.ofFn (D.answers (e.word x) (j x))) := by
  letI : Finite (Box A n L) := finite_box _ _ _
  refine (PT.columns (conversion p A n L (WordGame.bits (cap p n L)))
    (n := fun x => D.cols (e.word x)) (f := fun x => D.prepared (e.word x) (j x))
    (h.ptFeed e hj)).congr ?_
  intro x
  rw [answers,Time.Encode.output,Program.execute_spec]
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
    (h.ptPortAt (e.idx m) (hj.up m) (k := fun y => y.2) (PT.index e m))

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

/-- The generic algorithm on the actual indexed native tests. -/
def indexed {H : Type} {p L s : ℕ} [Fact p.Prime] (B : Block H p L s)
    (u : PZK.Word → PZK.Input.Instance) :
    Engine (Block.Symbols H) p (PZK.Input.Index.width*101) (IndexedTape.Plan.length p L) where
  I w := IndexedTape.Letter Key (PZK.Input.Index.Group (u w)) H
  t w := B.suite.t (u w)
  v w := B.tests (u w)
  bounded w := B.suite.bounded (u w)
  smaller w := B.compressed_le (u w)
  project w := view (u w)
  alphabet w := B.alphabet (u w)
  agree w := view_alphabet B (u w)
  mark _ := none
  signal := .inl none
  pinned _ _ := rfl

theorem indexed_eq {H : Type} [Fintype H] {p L s : ℕ} [Fact p.Prime] (B : Block H p L s)
    (u : PZK.Word → PZK.Input.Instance) (w : PZK.Word) :
    (indexed B u).records w = B.records (u w) := rfl

set_option synthInstance.maxSize 4096
/-- Native access parameters for one fixed compiled program. -/
abbrev Native (V : PZK.Compiled.Program) := (indexed V.params.fixed V.input).Ready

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
end Fast
