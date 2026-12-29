import Advance.ClassScan
import Advance.StackPrimrec
import Advance.CanonWide
/-! Two implementations of the finite row oracle. Ordinary clocked
multistack machines allow arbitrary arity and polynomial space and
time. Column programs use a finite stream transducer and synchronous
sweeps. Both have full public message semantics. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 620000
set_option Elab.async false
namespace LinearTest.Language
attribute [local irreducible] Hon.System.time Hon.System.span
open Time Time.Clock
open scoped Classical
variable {s : ℝ}
open Canon.General
open PolyStack (Computes)

/-- Unary counters and signed rows. The input r supplies independent
fair bits for the row. The port index j is used only for a column query.
The port drawn by the verifier is uniform on the announced row. -/
structure Machines (F : Word → Sampler) : Prop where
  tape : ∃ f, Computes f ∧ ∀ x, (f x 0 0).length = (F x).tape
  width : ∃ f, Computes f ∧ ∀ x, (f x 0 0).length = (F x).width
  name : Computes (fun x r _ => (F x).name r)
  label : Computes (fun x r j => (F x).label r j)
  arity : ∃ f, Computes f ∧ ∀ x r, (f x r 0).length = (F x).arity r
  rhs : ∃ f, Computes f ∧ ∀ x r, ((f x r 0).length == 1) = (F x).rhs r

open Primrec in
theorem Machines.effective {F : Word → Sampler} (h : Machines F) :
    Effective F := by
  have atZero : Primrec (fun x : Word => (x,(0:ℕ),(0:ℕ))) :=
    Primrec.id.pair ((const 0).pair (const 0))
  have two : Primrec (fun z : Word × ℕ => (z.1,z.2,(0:ℕ))) :=
    fst.pair (snd.pair (const 0))
  obtain ⟨t,ht,et⟩ := h.tape
  obtain ⟨w,hw,ew⟩ := h.width
  obtain ⟨a,ha,ea⟩ := h.arity
  obtain ⟨b,hb,eb⟩ := h.rhs
  exact ⟨((list_length.comp (ht.pr.comp atZero)).of_eq et).to_comp,
    ((list_length.comp (hw.pr.comp atZero)).of_eq ew).to_comp,
    (h.name.pr.comp two).to_comp,h.label.pr.to_comp,
    ((list_length.comp (ha.pr.comp two)).of_eq fun z => ea z.1 z.2).to_comp,
    ((Primrec.beq.comp (list_length.comp (hb.pr.comp two)) (const 1)).of_eq
      fun z => eb z.1 z.2).to_comp⟩

def Described (P : (Word → Sampler) → Prop) (G : Family) : Prop :=
  ∃ F, P F ∧ ∀ x, Nonempty (Models (F x) (G x))

def Polynomial (G : Family) : Prop :=
  Described Machines G ∨ Nonempty (Scans G)

def LIN (s : ℝ) := Recognizes Polynomial s
def LIN4 (s : ℝ) := Recognizes (fun G => (∀ x, Game.ArityFour (G x)) ∧ Polynomial G) s

theorem Polynomial.described {G : Family} (h : Polynomial G) :
    Described Effective G := by
  rcases h with ⟨F,hf,hm⟩ | hs
  · exact ⟨F,hf.effective,hm⟩
  · obtain ⟨S⟩ := hs
    exact ⟨_,S.effective.expand,fun x => (S.correct x).map Canon.Models.expand⟩

theorem described_upper {G : Family} (h : Described Effective G) :
    Canon.Renumbered G := by
  obtain ⟨_,hf,hm⟩ := h
  exact hf.renumbered hm

theorem Polynomial.accessible {G : Family} (h : Polynomial G) : Canon.Renumbered G :=
  described_upper h.described

theorem lin_upper (hs : s < 1) : LIN s ⊆ RE := upper hs fun _ => Polynomial.accessible

end LinearTest.Language
