import LastMile
import PTCore
import Mathlib.Data.Fintype.Prod

/-!
# Compiling bounded representative searches to the first-order model
The four logical tests concern only the original tapes and their ports.
All routines below are uniform in the word and in the source sampler.
-/
noncomputable section
namespace Fast

open PZK.LastMile
set_option maxHeartbeats 500000

structure Ready (O : PZK.Word → Oracle) : Prop where
  bounded : PZK.Binary.Bounded (fun w => (O w).N)
  count : ∀ {e : Env}, PT e (fun x => (O (e.word x)).N)
  single : ∀ {e : Env} {a : e.X → ℕ}, PT e a →
    PT e (fun x => (O (e.word x)).single (a x))
  rhs : ∀ {e : Env} {a : e.X → ℕ}, PT e a →
    PT e (fun x => (O (e.word x)).rhs (a x))
  sameRow : ∀ {e : Env} {a b : e.X → ℕ}, PT e a → PT e b →
    PT e (fun x => (O (e.word x)).sameRow (a x) (b x))
  samePort : ∀ {e : Env} {a b : e.X → ℕ}, PT e a → PT e b →
    PT e (fun x => (O (e.word x)).samePort (a x) (b x))

namespace Ready
variable {O : PZK.Word → Oracle} (h : Ready O)
    {e : Env} {a b : e.X → ℕ}

private theorem cong {A : Type} {f g : e.X → A} (p : PT e f)
    (q : ∀ x, f x = g x) : PT e g :=
  (funext q : f = g) ▸ p

include h in
theorem operation (op : Op) (ha : PT e a) (hb : PT e b) :
    PT e (fun x => op.eval (O (e.word x)) (a x) (b x)) := by
  cases op with
  | add => exact ha.add hb
  | mul => exact ha.mul hb
  | div => exact ha.div hb
  | mod => exact ha.mod hb
  | pair =>
    refine cong ((ha.lt hb).select ((hb.mul hb).add ha) (((ha.mul ha).add ha).add hb)) ?_
    intro x
    simp only [decide_eq_true_eq, Op.eval, Nat.pair]
  | low =>
    refine cong ((ha.lt hb).select ha hb) ?_
    intro x
    simp only [decide_eq_true_eq, Op.eval]
    split <;> omega
  | high =>
    refine cong ((ha.lt hb).select hb ha) ?_
    intro x
    simp only [decide_eq_true_eq, Op.eval]
    split <;> omega
  | eq => exact (ha.eq hb).table Bool.toNat
  | lt => exact (ha.lt hb).table Bool.toNat
  | sameRow => exact (h.sameRow ha hb).table Bool.toNat
  | samePort => exact (h.samePort ha hb).table Bool.toNat

private theorem switch {k : ℕ} (y : e.X → Fin k) (hy : PT e (fun x => (y x).val))
    {f : e.X → Fin k → ℕ} (hf : ∀ i, PT e (fun x => f x i)) :
    PT e (fun x => f x (y x)) := by
  suffices ∀ m : ℕ, ∃ g, PT e g ∧ ∀ x, (y x).val < m → g x = f x (y x) by
    obtain ⟨g,hg,eq⟩ := this k
    exact cong hg (fun x => eq x (y x).isLt)
  intro m
  induction m with
  | zero => exact ⟨_,PT.const (0:ℕ),fun x hx => by omega⟩
  | succ m ih =>
    obtain ⟨g,hg,eq⟩ := ih
    by_cases hm : m < k
    · refine ⟨_,(hy.eq (.const m)).select (hf ⟨m,hm⟩) hg,fun x hx => ?_⟩
      simp only [decide_eq_true_eq]
      split
      · rename_i hi
        exact congrArg (f x) (Fin.ext hi.symm)
      · exact eq x (by omega)
    · exact ⟨g,hg,fun x _ => eq x (by omega)⟩


private theorem last_eq (f : ℕ → ℕ × ℕ) (m : ℕ) :
    (scan f m).1 = Nat.findGreatest (fun i => (f i).1 = 1) (m-1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero =>
      simp only [scan, Nat.sub_self, Nat.findGreatest_zero]
      split <;> rfl
    | succ n =>
      simp only [scan, Nat.succ_sub_one, Nat.findGreatest_succ] at *
      rw [ih]

include h in
theorem compile (p : Term) (ha : PT e a) (hb : PT e b) :
    PT e (fun x => p.eval (O (e.word x)) (a x) (b x)) := by
  induction p generalizing e with
  | a => exact ha
  | b => exact hb
  | lit k => exact PT.const k
  | bin op _ _ ih ik => exact h.operation op (ih ha hb) (ik ha hb)
  | single _ ih => exact (h.single (ih ha hb)).table Bool.toNat
  | rhs _ ih => exact (h.rhs (ih ha hb)).table Bool.toNat
  | branch k p cases ih ik =>
    let y := fun x => (⟨p.eval (O (e.word x)) (a x) (b x)%(k+1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k+1))
    exact switch y ((ih ha hb).mod (.const _))
      (f:=fun x i => (cases i).eval (O (e.word x)) (a x) (b x)) (fun i => ik i ha hb)
  | last k test arg ih ik =>
    let n := fun x => k*(O (e.word x)).N - 1
    let t := fun x i => test.eval (O (e.word x)) i (arg.eval (O (e.word x)) (a x) (b x)) = 1
    have hn : PT e n := ((PT.const k).mul h.count).sub (.const 1)
    have hs : Fast.Small e n :=
      ((Fast.Small.const k).mul (Fast.Small.of_word h.bounded)).below (fun _ => Nat.sub_le _ _)
    have ht := ih (PT.index e (fun x => n x+1)) ((ik ha hb).up (fun x => n x+1))
    refine (hn.greatest (p:=t) hs (ht.eq (.const 1))).congr ?_
    intro x
    exact (last_eq (fun i => test.run (O (e.word x)) i
      (arg.eval (O (e.word x)) (a x) (b x))) (k*(O (e.word x)).N)).symm

include h in
theorem samplePT (ha : PT e a) {i : e.X → Fin 4} (hi : PT e i) :
    PT e (fun x => sample (O (e.word x)) (a x) (i x)) := by
  have hv := hi.table Fin.val
  exact ((h.compile rowCode ha hv).pair (h.compile colCode ha hv)).pair (h.compile ixCode ha hv)

include h in
theorem simulatePT (ha : PT e a) (hb : PT e b) {c : e.X → PZK.Simulation.Coins}
    (hc : PT e c) : PT e (fun x => simulator (O (e.word x)) (a x) (b x) (c x)) := by
  have h₁ := (h.compile arCode ha hb).eq (.const 1)
  have h₂ := (h.compile rhsCode ha hb).eq (.const 1)
  have h₃ := PT.tuple (f:=fun x i => decide ((hitCode i).eval (O (e.word x)) (a x) (b x) = 1))
    (fun i => (h.compile (hitCode i) ha hb).eq (.const 1))
  exact (h₁.pair (h₂.pair (h₃.pair hc))).table (fun u => outputTable u.1 u.2.1 u.2.2.1 u.2.2.2)

include h in
theorem gradePT (ha : PT e a) {i : e.X → Fin 4} (hi : PT e i)
    {k : Fin 5} {w : e.X → Fin k.val → Bool} (hw : PT e w)
    {b : e.X → Bool} (hb : PT e b) :
    PT e (fun x => check (O (e.word x)) (a x) (i x) (k:=k) (w x) (b x)) := by
  have hr := (h.compile rhsCode ha (.const 0)).eq (.const 1)
  exact (hr.pair (hi.pair (hw.pair hb))).table (fun u =>
    gradeTable u.1 u.2.1 (k:=k) u.2.2.1 u.2.2.2)

end Ready

end Fast


namespace Fast
open LinearTest Game Parity PZK PZK.LastMile
set_option maxHeartbeats 650000

/-- The seven field interfaces of a finite game family, using first-order
    programs, including the input-dependent widths and identifiers. -/
structure FieldsPT (F : Family) : Prop where
  tape : ∀ e : Env, PT e (fun x => (F (e.word x)).tape)
  rows : ∀ e : Env, PT e (fun x => (F (e.word x)).rows)
  vars : ∀ e : Env, PT e (fun x => (F (e.word x)).vars)
  draw : ∀ {e : Env} {j : e.X → ℕ}, PT e j →
    PT e (fun x => ((F (e.word x)).draw (TapeRecord.coins _ (j x))).val)
  arity : ∀ {e : Env} {r : ∀ x, Fin (F (e.word x)).rows},
    PT e (fun x => (r x).val) → PT e (fun x => (F (e.word x)).arity (r x))
  rhs : ∀ {e : Env} {r : ∀ x, Fin (F (e.word x)).rows},
    PT e (fun x => (r x).val) → PT e (fun x => (F (e.word x)).rhs (r x))
  port : ∀ {e : Env} {r : ∀ x, Fin (F (e.word x)).rows}
    {i : ∀ x, Fin ((F (e.word x)).arity (r x))},
    PT e (fun x => (r x).val) → PT e (fun x => (i x).val) →
    PT e (fun x => ((F (e.word x)).port (r x) (i x)).val)

namespace FieldsPT
open TapeRecord

def rowSearch : Term := .last 1 (.bin .sameRow .a .b) .a
def colSearch : Term := .last 4 (.bin .samePort .a .b) (.bin .add (.bin .mul (.lit 4) .a) .b)

section
variable {R V : Type} [DecidableEq R] [DecidableEq V] {t : ℕ}
    (s : Bits t → TapeRecord R V)

theorem rowSearch_eq (j : ℕ) : rowSearch.eval (LastMile.source s) j 0 =
    (rowID s (coins t j)).val := by
  rw [rowSearch,Term.measured_last _ _ _ (rowAt s) _ (fun _ _ => rfl),one_mul,
    (measured_eq _ _ _).1]
  rfl

theorem colSearch_eq (j i : ℕ) (hi : i < 4) : colSearch.eval (LastMile.source s) j i =
    (portID s (coins t j) (col i)).val := by
  rw [colSearch,Term.measured_last _ _ _ (portAt s) _ (fun _ _ => rfl),(measured_eq _ _ _).1]
  change last (portAt s) (portAt s (4*j+i)) _ = _
  rw [show portAt s (4*j+i) = (s (coins t j)).label (col i) by
      rw [portAt,show (4*j+i)/4 = j by omega,show col (4*j+i) = col i from
        Fin.ext (show (4*j+i)%4 = i%4 by omega)]]
  rfl
end

variable {R V : Word → Type} [∀ w, DecidableEq (R w)] [∀ w, DecidableEq (V w)]
    {t : Word → ℕ} {s : ∀ w, Bits (t w) → TapeRecord (R w) (V w)}
    {G : Family} (m : ∀ w, Models (s w) (G w))

theorem of_models (h : Ready (fun w => LastMile.source (s w)))
    (ht : ∀ e : Env, PT e (fun x => t (e.word x))) : FieldsPT (fun w => (m w).game) := by
  constructor
  · exact ht
  · exact fun _ => h.count
  · exact fun _ => (PT.const 4).mul h.count
  · intro e j hj
    exact (h.compile rowSearch hj (.const 0)).congr (fun _ => rowSearch_eq _ _)
  · intro e r hr
    exact (h.single hr).table (fun b => if b then 1 else 4)
  · intro e r hr
    exact h.rhs hr
  · intro e r i hr hi
    exact (h.compile colSearch hr hi).congr (fun x => colSearch_eq _ _ _
      ((i x).isLt.trans_le ((m _).four _)))

end FieldsPT

end Fast
