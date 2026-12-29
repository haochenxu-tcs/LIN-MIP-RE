import LinearTest.Flat
import Mathlib.Computability.Halting

/-!
# Compiling an effective game family to finite tables

The numerical checker needs primitive recursive lookups. Only total
computability is required of the input game. We first materialize all
valid table entries, then implement lookups by list indexing with a fixed
default outside the ranges. Repeated random tapes remain distinct.
-/

namespace LinearTest.Flat

structure Effective {X : Type} [Primcodable X] (t : X → Table) : Prop where
  rows : Computable fun x => (t x).rows
  vars : Computable fun x => (t x).vars
  tapes : Computable fun x => (t x).tapes
  draw : Computable fun p : X × ℕ => (t p.1).draw p.2
  arity : Computable fun p : X × ℕ => (t p.1).arity p.2
  port : Computable fun p : X × ℕ × ℕ => (t p.1).port p.2.1 p.2.2
  answers : Computable fun p : X × ℕ => (t p.1).answers p.2
  accept : Computable fun p : X × ℕ × ℕ × ℕ × Bool =>
    (t p.1).accept p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

/-- A port records the variable and both acceptance bits for each Alice answer. -/
abbrev PackedPort := ℕ × List (Bool × Bool)

/-- A row records its arity, answer count and ports. -/
abbrev PackedRow := ℕ × ℕ × List PackedPort

/-- Finite data consisting of size fields, the tape map and the rows. -/
abbrev Packed := (ℕ × ℕ × ℕ) × List ℕ × List PackedRow

private def lookRow (p : Packed) (r : ℕ) : PackedRow := p.2.2.getD r default
private def lookPort (p : Packed) (r i : ℕ) : PackedPort :=
  (lookRow p r).2.2.getD i default

def unpack (p : Packed) : Table where
  rows := p.1.1
  vars := p.1.2.1
  tapes := p.1.2.2
  draw t := p.2.1.getD t 0
  arity r := (lookRow p r).1
  answers r := (lookRow p r).2.1
  port r i := (lookPort p r i).1
  accept r i a b :=
    let bits := (lookPort p r i).2.getD a default
    bif b then bits.1 else bits.2

variable {X : Type} [Primcodable X]

open Primrec in
private theorem pr_row {p : X → Packed} {r : X → ℕ} (hp : Primrec p) (hr : Primrec r) :
    Primrec fun x => lookRow (p x) (r x) :=
  (list_getD default).comp (snd.comp (snd.comp hp)) hr

open Primrec in
private theorem pr_port {p : X → Packed} {r i : X → ℕ} (hp : Primrec p) (hr : Primrec r)
    (hi : Primrec i) : Primrec fun x => lookPort (p x) (r x) (i x) :=
  (list_getD default).comp (snd.comp (snd.comp (pr_row hp hr))) hi

open Primrec in
theorem unpack_access : Access unpack where
  rows := fst.comp fst
  vars := fst.comp (snd.comp fst)
  tapes := snd.comp (snd.comp fst)
  draw := (list_getD 0).comp (fst.comp (snd.comp fst)) snd
  arity := fst.comp (pr_row fst snd)
  answers := fst.comp (snd.comp (pr_row fst snd))
  port := fst.comp (pr_port fst (fst.comp snd) (snd.comp snd))
  accept := by
    have bits : Primrec fun x : Packed × ℕ × ℕ × ℕ × Bool =>
        (lookPort x.1 x.2.1 x.2.2.1).2.getD x.2.2.2.1 default :=
      (list_getD default).comp
        (snd.comp (pr_port fst (fst.comp snd) (fst.comp (snd.comp snd))))
        (fst.comp (snd.comp (snd.comp snd)))
    exact Primrec.cond (snd.comp (snd.comp (snd.comp snd))) (fst.comp bits) (snd.comp bits)

private def tabulate {Y : Type} (n : ℕ) (f : ℕ → Y) : List Y := (List.range n).map f

private theorem get_tabulate {Y : Type} {n i : ℕ} (f : ℕ → Y) (d : Y) (hi : i < n) :
    (tabulate n f).getD i d = f i := by
  have h : i < ((List.range n).map f).length := by simpa using hi
  rw [tabulate, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem_map,
    List.getElem_range, Option.getD_some]

open Computable in
private theorem computable_tabulate {Y : Type} [Primcodable Y]
    {n : X → ℕ} {f : X × ℕ → Y} (hn : Computable n) (hf : Computable f) :
    Computable fun x => tabulate (n x) fun i => f (x, i) := by
  let step (x : X) (p : ℕ × List Y) := p.2 ++ [f (x, p.1)]
  have hs : Computable₂ step := Computable₂.mk
    (list_concat.comp (snd.comp snd) (hf.comp (fst.pair (fst.comp snd))))
  apply (Computable.nat_rec hn (Computable.const []) hs).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ m ih => simp only [Nat.rec, step, ih, tabulate, List.range_succ, List.map_append,
      List.map_cons, List.map_nil]

private def encodePort (T : Table) (r i : ℕ) : PackedPort :=
  (T.port r i, tabulate (T.answers r) fun a => (T.accept r i a true, T.accept r i a false))

private def encodeRow (T : Table) (r : ℕ) : PackedRow :=
  (T.arity r, T.answers r, tabulate (T.arity r) (encodePort T r))

def pack (T : Table) : Packed :=
  ((T.rows, T.vars, T.tapes), tabulate T.tapes T.draw, tabulate T.rows (encodeRow T))

variable {t : X → Table}

open Primrec in
private theorem reindex_bits {A B C D : Type} [Primcodable A] [Primcodable B]
    [Primcodable C] [Primcodable D] (b : Bool) :
    Primrec fun p : ((A × B) × C) × D => (p.1.1.1, p.1.1.2, p.1.2, p.2, b) :=
  (fst.comp (fst.comp fst)).pair
    ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair (snd.pair (Primrec.const b))))

private theorem computable_bit (ht : Effective t) (b : Bool) :
    Computable fun p : ((X × ℕ) × ℕ) × ℕ =>
      (t p.1.1.1).accept p.1.1.2 p.1.2 p.2 b := by
  have h := ht.accept.comp (reindex_bits (A := X) (B := ℕ) (C := ℕ) (D := ℕ) b).to_comp
  exact h.of_eq fun _ => rfl

open Computable in
private theorem computable_port (ht : Effective t) :
    Computable fun p : (X × ℕ) × ℕ => encodePort (t p.1.1) p.1.2 p.2 := by
  have argp : Computable fun p : (X × ℕ) × ℕ => (p.1.1, p.1.2, p.2) :=
    (fst.comp fst).pair ((snd.comp fst).pair snd)
  exact (ht.port.comp argp).pair
    (computable_tabulate (ht.answers.comp fst)
      ((computable_bit ht true).pair (computable_bit ht false)))

private theorem computable_row (ht : Effective t) :
    Computable fun p : X × ℕ => encodeRow (t p.1) p.2 :=
  ht.arity.pair (ht.answers.pair (computable_tabulate ht.arity (computable_port ht)))

theorem Effective.computable_pack (ht : Effective t) :
    Computable fun x => pack (t x) :=
  (ht.rows.pair (ht.vars.pair ht.tapes)).pair
    ((computable_tabulate ht.tapes ht.draw).pair (computable_tabulate ht.rows (computable_row ht)))

/-- A game is unchanged on every valid tape, row, port and answer.
The choices of enumerations of tapes and answers are preserved. -/
def Fits.packed {G : Game.LCS} {T : Table} (h : Fits G T) : Fits G (unpack (pack T)) := by
  have hr (r : Fin G.rows) : lookRow (pack T) r.val = encodeRow T r.val :=
    get_tabulate _ _ (h.rows.symm ▸ r.isLt)
  have hi (r : Fin G.rows) (i : Fin (G.arity r)) :
      lookPort (pack T) r.val i.val = encodePort T r.val i.val := by
    rw [lookPort, hr]
    exact get_tabulate (encodePort T r.val) _ (by rw [h.arity]; exact i.isLt)
  have ha (r : Fin G.rows) : (unpack (pack T)).answers r.val = T.answers r.val := by
    simp only [unpack, hr, encodeRow]
  refine {
    rows := h.rows
    vars := h.vars
    tape := h.tape
    ans := fun r => (h.ans r).trans (finCongr (ha r).symm)
    draw := ?_
    arity := ?_
    port := ?_
    accept := ?_
  }
  · intro t
    exact (get_tabulate T.draw 0 (h.tape t).isLt).trans (h.draw t)
  · intro r
    simpa only [unpack, hr, encodeRow] using h.arity r
  · intro r i
    simpa only [unpack, hi, encodePort] using h.port r i
  · intro r i a b
    change (bif b then ((lookPort (pack T) r.val i.val).2.getD (h.ans r a).val default).1
      else ((lookPort (pack T) r.val i.val).2.getD (h.ans r a).val default).2) = _
    rw [hi]
    simp only [encodePort, get_tabulate _ _ (h.ans r a).isLt]
    cases b <;> exact h.accept r i a _

/-- Factor a computable description through a primitive recursively readable
table. The input-dependent materialization need only be computable. -/
theorem compile {t : X → Table} (ht : Effective t) (G : X → Game.LCS)
    (hfit : ∀ x, Nonempty (Fits (G x) (t x))) :
    ∃ p : X → Packed, Computable p ∧ Access unpack ∧
      ∀ x, Nonempty (Fits (G x) (unpack (p x))) :=
  ⟨_, ht.computable_pack, unpack_access, fun x => (hfit x).map Fits.packed⟩

end LinearTest.Flat
