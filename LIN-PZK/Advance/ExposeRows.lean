import Advance.ExposeAliases
import Advance.ClockExactRows

/-! # Actual arithmetic-table row outputs on all structural source tapes -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 720000
namespace LinearTest.Time.Clock
open Table8 Parity Encode Structural
open scoped Classical

variable {a : ℕ} (H : PolyGate.Poly a) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U) (p : ℕ) [Fact p.Prime]

theorem rowSpec_coherent (i : ℕ) (x y : Structural.tape H A i p) :
    (rowSpec H A p i x).1 = (rowSpec H A p i y).1 →
      rowSpec H A p i x = rowSpec H A p i y := by
  let P := A.pad (machines H) i
  let D := presentation H A
  let w := reflection p (D.tests i) (D.y i)
  let j := phasePin p P.Alphabet (fullWidth P) (arity H) (Structural.width H A)
  exact (expose_congr (injectLetter p P.pos (localAlphabet P)) (code p P) w j P.pos
    (ticket (lists w _) j x) (ticket (lists w _) j y)).mp

theorem rowSpec_distinct (i : ℕ) (x : Structural.tape H A i p)
    (hs : (rowSpec H A p i x).2.1 = false) :
    Function.Injective (rowSpec H A p i x).2.2.2 := by
  intro u v he
  exact ((rowSpec_ports H A p i x u v).mp he).resolve_left (by rw [hs]; decide)

theorem rowSpec_shape (i : ℕ) (x : Structural.tape H A i p) :
    let r := rowSpec H A p i x
    let G := (presentation H A).verifier p i
    (if r.2.1 then 1 else 4) = G.arity (G.draw (reindex _ _ x)) ∧
      r.2.2.1 = G.rhs (G.draw (reindex _ _ x)) := by
  let P := A.pad (machines H) i
  let D := presentation H A
  let w := reflection p (D.tests i) (D.y i)
  let j := phasePin p P.Alphabet (fullWidth P) (arity H) (Structural.width H A)
  exact expose_shape (injectLetter p P.pos (localAlphabet P)) (code p P) w j x

theorem rowSpec_cross (i : ℕ) (x y : Structural.tape H A i p) :
    let G := (presentation H A).verifier p i
    ∀ (u : Fin (G.arity (G.draw (reindex _ _ x))))
      (v : Fin (G.arity (G.draw (reindex _ _ y)))),
      (rowSpec H A p i x).2.2.2 (four u.val) = (rowSpec H A p i y).2.2.2 (four v.val) ↔
        G.port (G.draw (reindex _ _ x)) u = G.port (G.draw (reindex _ _ y)) v := by
  let P := A.pad (machines H) i
  let D := presentation H A
  let w := reflection p (D.tests i) (D.y i)
  let j := phasePin p P.Alphabet (fullWidth P) (arity H) (Structural.width H A)
  exact expose_cross (injectLetter p P.pos (localAlphabet P)) (code p P) w j P.pos x y

end LinearTest.Time.Clock
