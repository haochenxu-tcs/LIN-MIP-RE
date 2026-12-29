import Advance.ClockRows

/-! The row oracle on the selected machine family, on every random tape.
All four searches use the same public occurrence, irrespective of which
incidence was sampled. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1800000
namespace LinearTest.Time.Clock
open Table8 Parity Encode Structural
open scoped Classical

variable {a : ℕ} (H : PolyGate.Poly a) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U) (p : ℕ) [Fact p.Prime]

def sampled (q : Verifier H A p) (i : ℕ)
    (x : Structural.tape H A i p) (c : Digits 2) :=
  gather (Nat.succ_pos _) (query p q (digits i)
    (deal p _ (0+A.time) (arity H) (bits H A p) (x,c)))

def rowSpec (i : ℕ) (x : Structural.tape H A i p) :=
  let P := A.pad (machines H) i
  let D := presentation H A
  let w := reflection p (D.tests i) (D.y i)
  let j := phasePin p P.Alphabet (fullWidth P) (arity H) (Structural.width H A)
  expose (injectLetter p P.pos (localAlphabet P)) (code p P) w j
    (ticket (lists w _) j x)

theorem rowSpec_ports (i : ℕ) (x : Structural.tape H A i p) (u v : Fin 4) :
    let r := rowSpec H A p i x
    r.2.2.2 u = r.2.2.2 v ↔ r.2.1 = true ∨ u = v := by
  let P := A.pad (machines H) i
  let D := presentation H A
  let w := reflection p (D.tests i) (D.y i)
  let j := phasePin p P.Alphabet (fullWidth P) (arity H) (Structural.width H A)
  exact expose_ports (injectLetter p P.pos (localAlphabet P)) (code p P) w j P.pos
    (ticket (lists w _) j x) u v

theorem rowSpec_exact (i : ℕ) (x y : Structural.tape H A i p) :
    (rowSpec H A p i x).1 = (rowSpec H A p i y).1 ↔
      ((presentation H A).verifier p i).draw (reindex _ _ x) =
      ((presentation H A).verifier p i).draw (reindex _ _ y) := by
  let P := A.pad (machines H) i
  let D := presentation H A
  let w := reflection p (D.tests i) (D.y i)
  let j := phasePin p P.Alphabet (fullWidth P) (arity H) (Structural.width H A)
  exact expose_row (injectLetter p P.pos (localAlphabet P)) (code p P) w j P.pos x y

theorem row_oracle :
    ∃ q : Verifier H A p, ∀ i, Canonical i (number i) →
      (∀ x c, sampled H A p q i x c = rowSpec H A p i x) ∧
      Set.range (evaluate p q (Nat.succ_pos _) (digits i)) =
        Set.range (Game.score (G:=(presentation H A).verifier p i)) := by
  obtain ⟨q,hq⟩ := machine H A p
  refine ⟨q,fun i hi => ⟨?_,by rw [evaluate_eq]; exact (hq i hi).2⟩⟩
  intro x c
  have ho (j : Fin 4) : query p q (digits i) (deal p _ (0+A.time) (arity H)
      (bits H A p) (x,c)) j =
      intended p (A.pad (machines H) i) ((presentation H A).tests i)
        ((presentation H A).y i) (Structural.width H A) x (two j) :=
    (query_law p q (digits i) x c j).trans
      (((hq i hi).1 x (two j)).trans (actual_exact H A p i hi x (two j)))
  unfold sampled
  rw [funext ho]
  rfl

end LinearTest.Time.Clock
