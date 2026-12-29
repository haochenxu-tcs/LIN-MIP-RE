import Advance.ClockOutcome

/-! The actual arithmetic-table verifier family. One program is selected
before quantifying over any machine code, trial or strategy. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1200000
namespace LinearTest.Time.Clock
open Table8 Parity Encode Structural
open scoped Classical

variable {a : ℕ} (H : PolyGate.Poly a) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U)
    (p : ℕ) [Fact p.Prime]

abbrev alphabet (H : PolyGate.Poly a) (U : Type) := Hon.Native 8 (Tokens H) U
abbrev bits := B p (arity H) (Structural.width H A)
abbrev Verifier := Device p (0+A.time) (arity H) (Structural.width H A) (bits H A p) (alphabet H U)
abbrev Index := Trials p (0+A.time) (arity H) (bits H A p)
abbrev inlet := supply p (0+A.time) (arity H) (bits H A p)

def actual (z : Index H A p) :=
  render p (bits H A p) anchor (structuralTable H A) (constant_width H A templateWidth)
    (fun i => subroutine H A i (digits i)) none z

theorem actual_wire : Wired (inlet H A p) (actual H A p) := by
  refine render_wire p (bits H A p) anchor (structuralTable H A)
    (constant_width H A templateWidth) (fun i => subroutine H A i (digits i)) none ?_
  intro u hu
  have hh := hu.zipWith ((Wired.start (inlet H A p)).map Prod.fst)
    (fun z d => (z.1.2.2.2,d,z.2.1,z.2.2))
  apply (hh.run (maskProgram H A)).congr
  intro z i
  simp only [subroutine,Program.execute_spec,Program.buffer_eq]
  rfl

theorem actual_exact (i : ℕ) (hi : Canonical i (number i))
    (x : Structural.tape H A i p) (c : Digits 2) :
    let P := A.pad (machines H) i
    let D := presentation H A
    actual H A p ⟨i,x,c⟩ =
      intended p P (D.tests i) (D.y i) (Structural.width H A) x c := by
  have hF : (A.pad (machines H) i).Fixed (Finset.univ.image Table8.move) :=
    Draw.padded_fixed A.time (Hon.Aux 8 (Tokens H) U) (instancePlan H i)
      (Table8.steps H (Nat.succ_pos _) i)
  have hb := (A.pad (machines H) i).full_bounded ((presentation H A).name i)
    ((presentation H A).v i) hF (A.le_span templateWidth) ((presentation H A).bounded i)
  funext d
  exact emitCol_ok p (A.pad (machines H) i) anchor (structuralTable H A)
    (constant_width H A templateWidth) (subroutine H A i (digits i))
    (subroutine_ok H A i (digits i) (digits_ok i hi)) ((presentation H A).tests i) hb
    (scheme H A i) none x c d

theorem machine :
    ∃ q : Verifier H A p, ∀ i, Canonical i (number i) →
      (∀ x c, transcript p q (digits i)
          (deal p _ (0+A.time) (arity H) (bits H A p) (x,c)) = actual H A p ⟨i,x,c⟩) ∧
      Set.range (outcome p q (Nat.succ_pos _) (digits i)) =
        Set.range (Game.score (G:=(presentation H A).verifier p i)) := by
  obtain ⟨q,hq⟩ := (actual_wire H A p).execute
  refine ⟨q,fun i hi => ⟨fun x c => (hq ⟨i,x,c⟩).1,?_⟩⟩
  refine exact_range p (A.pad (machines H) i) ((presentation H A).tests i)
    ((presentation H A).y i) (L:=Structural.width H A) q (digits i) ?_
  exact fun x c => (hq ⟨i,x,c⟩).1.trans (actual_exact H A p i hi x c)

end LinearTest.Time.Clock
