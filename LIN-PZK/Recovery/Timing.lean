import Recovery.TimeVerifier
import Recovery.Programs

/-! Fix the arithmetic polynomial and the structural source before
quantifying over languages. The time bound counts the named stream and
buffer programs. Each equality of scores is for every original strategy. -/
noncomputable section
namespace LinearTest.Recovery
open Finset Table8 Time Time.Structural Reduction
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

variable (W : Universal) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity W.H) (Tokens W.H) U)
    (p : ℕ) [Fact p.Prime]

def Timed (G : ℕ → Game.LCS) : Prop :=
  (∀ i, G i = (presentation W.H A).verifier p i) ∧
  ∀ B : List Bool → Prop, REPred B →
    ∃ (e L : List Bool → ℕ) (T : Time.Stream) (K : ℕ), Primrec e ∧ Primrec L ∧
    ∀ x, T.eval (K + 2 + 61*x.length) x = some (number (e x), number (L x)) ∧
      (B x ↔ halts (e x)) ∧
      Canonical (e x) (number (e x)) ∧ L x = 2^((e x).log2+1) ∧
      (∀ z, (Structural.run W.H A (e x) (digits (e x)) p z).2 ≤
        Structural.bound W.H A p (K + 60*x.length)) ∧
      Game.ArityFour (G (e x)) ∧ (B x → Game.attained (G (e x))) ∧
      ∀ S : Game.Strategy ((presentation W.H A).verifier p (e x)),
      let P := A.pad (machines W.H) (e x)
      let D := presentation W.H A
      (𝔼 z : Structural.tape W.H A (e x) p, 𝔼 c, Encode.interpreted p (Encode.alphabet P p)
        (D.tests (e x)) (D.y (e x)) S ((Encode.ordered p _ _).symm z)
        (Structural.run W.H A (e x) (digits (e x)) p z).1 c) = Game.score S

theorem join_time (G : ℕ → Game.LCS) (hg : ∀ i, G i = (presentation W.H A).verifier p i)
    (har : ∀ i, Game.ArityFour (G i)) (hy : ∀ i, halts i → Game.attained (G i)) :
    Timed W A p G := by
  refine ⟨hg,?_⟩
  intro B hB
  obtain ⟨e,L,T,K,he,hL,h⟩ := timed_verifier W.H A p hB
  refine ⟨e,L,T,K,he,hL,?_⟩
  intro x
  obtain ⟨t,hx,a,b,c,d⟩ := h x
  exact ⟨t,hx,a,b,c,har _,fun h' => hy _ (hx.mp h'),d⟩

end LinearTest.Recovery
