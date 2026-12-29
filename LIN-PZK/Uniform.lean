import Resources
import Advance.StackPrimrec
import LinearTest.Upper

/-!
# Uniform row access and the upper inclusion

Use the reference finite-control binary stack machines. Each data field
has one fixed transition table with a polynomial clock valid for every
input and every tape. Natural arguments are read least significant bit
first. Row and variable identifiers are binary. Tape length and arity are
unary, so materializing a full tape and an answer takes polynomial time.
-/

namespace PZK
open LinearTest LinearTest.PolyStack LinearTest.Game

/-- Each output symbol contributes its low bit, first digit least significant. -/
def stackNumber (w : List ℕ) : ℕ :=
  w.foldr (fun d a => d % 2 + 2 * a) 0

open Primrec in
theorem stackNumber_pr : Primrec stackNumber := by
  let step (_ : List ℕ) (p : ℕ × ℕ) := p.1 % 2 + 2 * p.2
  have hs : Primrec₂ step := Primrec₂.mk (nat_add.comp
    (nat_mod.comp (fst.comp snd) (const 2)) (nat_mul.comp (const 2) (snd.comp snd)))
  exact list_foldr .id (const 0) hs

/-- A fixed polynomial-time sampler and row lookup interface.
Only the low tape bits matter for the row. The numerical access routines
may return arbitrary extensions at invalid row or port indices. -/
structure Uniform (F : Family) : Prop where
  rows : ∃ f, Computes f ∧ ∀ x, stackNumber (f x 0 0) = (F x).rows
  vars : ∃ f, Computes f ∧ ∀ x, stackNumber (f x 0 0) = (F x).vars
  tape : ∃ f, Computes f ∧ ∀ x, (f x 0 0).length = (F x).tape
  draw : ∃ f, Computes f ∧ ∀ x r,
    stackNumber (f x r 0) = ((F x).draw (fun i => Flat.bits r i.val)).val
  arity : ∃ f, Computes f ∧ ∀ x (r : Fin (F x).rows),
    (f x r.val 0).length = (F x).arity r
  port : ∃ f, Computes f ∧ ∀ x (r : Fin (F x).rows) (i : Fin ((F x).arity r)),
    stackNumber (f x r.val i.val) = ((F x).port r i).val
  rhs : ∃ f, Computes f ∧ ∀ x (r : Fin (F x).rows),
    ((f x r.val 0).length == 1) = (F x).rhs r

namespace Uniform
open Primrec
variable {F : Family} (u : Uniform F)

private theorem zero_pr : Primrec (fun x : Word => (x,(0:ℕ),(0:ℕ))) :=
  Primrec.id.pair ((const 0).pair (const 0))

private theorem row_pr : Primrec (fun z : Word × ℕ => (z.1,z.2,(0:ℕ))) :=
  fst.pair (snd.pair (const 0))

include u

theorem rows_pr : Primrec fun x => (F x).rows := by
  obtain ⟨f,hf,he⟩ := u.rows
  exact (stackNumber_pr.comp (hf.pr.comp zero_pr)).of_eq he

theorem vars_pr : Primrec fun x => (F x).vars := by
  obtain ⟨f,hf,he⟩ := u.vars
  exact (stackNumber_pr.comp (hf.pr.comp zero_pr)).of_eq he

theorem tape_pr : Primrec fun x => (F x).tape := by
  obtain ⟨f,hf,he⟩ := u.tape
  exact (list_length.comp (hf.pr.comp zero_pr)).of_eq he

theorem draw_pr : Primrec fun p : Word × ℕ =>
    ((F p.1).draw (fun i => Flat.bits p.2 i.val)).val := by
  obtain ⟨f,hf,he⟩ := u.draw
  exact (stackNumber_pr.comp (hf.pr.comp row_pr)).of_eq fun p => he p.1 p.2

theorem arity_pr : ∃ f : Word × ℕ → ℕ, Primrec f ∧
    ∀ x (r : Fin (F x).rows), f (x,r.val) = (F x).arity r := by
  obtain ⟨f,hf,he⟩ := u.arity
  exact ⟨_,list_length.comp (hf.pr.comp row_pr),he⟩

theorem port_pr : ∃ f : Word × ℕ × ℕ → ℕ, Primrec f ∧
    ∀ x (r : Fin (F x).rows) (i : Fin ((F x).arity r)),
      f (x,r.val,i.val) = ((F x).port r i).val := by
  obtain ⟨f,hf,he⟩ := u.port
  exact ⟨_,stackNumber_pr.comp hf.pr,he⟩

theorem rhs_pr : ∃ f : Word × ℕ → Bool, Primrec f ∧
    ∀ x (r : Fin (F x).rows), f (x,r.val) = (F x).rhs r := by
  obtain ⟨f,hf,he⟩ := u.rhs
  exact ⟨_,Primrec.beq.comp (list_length.comp (hf.pr.comp row_pr)) (const 1),he⟩

theorem access : Flat.ClockAccess F := by
  obtain ⟨a,ha,ea⟩ := u.arity_pr
  obtain ⟨p,hp,ep⟩ := u.port_pr
  obtain ⟨b,hb,eb⟩ := u.rhs_pr
  exact ⟨u.rows_pr.to_comp, u.vars_pr.to_comp, u.tape_pr.to_comp, u.draw_pr.to_comp,
    ⟨a,ha.to_comp,ea⟩, ⟨p,hp.to_comp,ep⟩, ⟨b,hb.to_comp,eb⟩⟩

theorem tape_bound : ∃ C D, ∀ x, (F x).tape ≤ PolyStack.budget C D x := by
  obtain ⟨f,⟨M,C,D,h⟩,he⟩ := u.tape
  refine ⟨C,D,fun x => ?_⟩
  rw [← he, ← h]
  exact M.run_length C D x 0 0

/-- The upper inclusion only needs perfect completeness and the gap.
The language recognizer enumerates strict rational score certificates. -/
theorem upper {s : ℝ} {L : Language} (hs : s < 1)
    (yes : ∀ x, L x → attained (F x))
    (no : ∀ x, ¬ L x → value (F x) ≤ s) : REPred L :=
  Flat.lin_upper u.access hs yes no

end Uniform
end PZK
