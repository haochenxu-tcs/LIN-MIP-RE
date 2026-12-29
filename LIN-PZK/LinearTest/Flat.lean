import LinearTest.Game
import Mathlib.Computability.Primrec

/-!
# An explicit numerical checker for P §6

All index loops have natural upper bounds. Tapes are counted with
multiplicity. There is a single Alice block per row and a single Bob
block per variable. No test involves an optimization or an equality test
between unknown real entries of a matrix.
-/
noncomputable section
namespace LinearTest.Flat
open Finset Game

structure Table where
  rows : ℕ
  vars : ℕ
  tapes : ℕ
  draw : ℕ → ℕ
  arity : ℕ → ℕ
  port : ℕ → ℕ → ℕ
  answers : ℕ → ℕ
  accept : ℕ → ℕ → ℕ → Bool → Bool

structure Fits (G : LCS) (T : Table) where
  rows : T.rows = G.rows
  vars : T.vars = G.vars
  tape : (Fin G.tape → Bool) ≃ Fin T.tapes
  ans : ∀ r, Game.Answer G r ≃ Fin (T.answers r.val)
  draw : ∀ t, T.draw (tape t).val = (G.draw t).val
  arity : ∀ r : Fin G.rows, T.arity r.val = G.arity r
  port : ∀ (r : Fin G.rows) (i : Fin (G.arity r)), T.port r.val i.val = (G.port r i).val
  accept : ∀ (r : Fin G.rows) (i : Fin (G.arity r)) (a : Game.Answer G r) b,
    T.accept r.val i.val (ans r a).val b = Game.accepts (G := G) r i a b

structure Access {X : Type} [Primcodable X] (t : X → Table) : Prop where
  rows : Primrec fun x => (t x).rows
  vars : Primrec fun x => (t x).vars
  tapes : Primrec fun x => (t x).tapes
  draw : Primrec fun p : X × ℕ => (t p.1).draw p.2
  arity : Primrec fun p : X × ℕ => (t p.1).arity p.2
  port : Primrec fun p : X × ℕ × ℕ => (t p.1).port p.2.1 p.2.2
  answers : Primrec fun p : X × ℕ => (t p.1).answers p.2
  accept : Primrec fun p : X × ℕ × ℕ × ℕ × Bool =>
    (t p.1).accept p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

abbrev Block := ℕ → ℕ → ℂ
structure Data where
  state : ℕ → ℕ → ℕ → ℕ → ℂ
  alice : ℕ → ℕ → Block
  bob : ℕ → Bool → Block

def gram (d : ℕ) (A : Block) (i j : ℕ) : ℂ :=
  ∑ k ∈ range d, star (A k i) * A k j

def rho (d e : ℕ) (D : Data) (i j k l : ℕ) : ℂ :=
  ∑ u ∈ range d, ∑ v ∈ range e, star (D.state u v i j) * D.state u v k l

def tr (d e : ℕ) (D : Data) : ℝ :=
  (∑ i ∈ range d, ∑ j ∈ range e, rho d e D i j i j).re

def born (d e : ℕ) (D : Data) (A B : Block) : ℝ :=
  (∑ i ∈ range d, ∑ j ∈ range e, ∑ k ∈ range d, ∑ l ∈ range e,
      rho d e D i j k l * (gram d A k i * gram e B l j)).re

def ar (T : Table) (d : ℕ) (D : Data) (r i j : ℕ) : ℂ :=
  (if i = j then 1 else 0) - ∑ a ∈ range (T.answers r), gram d (D.alice r a) i j

def br (e : ℕ) (D : Data) (v i j : ℕ) : ℂ :=
  (if i = j then 1 else 0) - ∑ b : Bool, gram e (D.bob v b) i j

def good (d : ℕ) (A : Block) : Prop :=
  ∀ i < d, (∑ j ∈ range d, if i = j then 0 else |(A i j).re| + |(A i j).im|) < (A i i).re

def incident (T : Table) (d e : ℕ) (D : Data) (r i : ℕ) : ℝ :=
  ∑ a ∈ range (T.answers r), ∑ b : Bool,
    if T.accept r i a b then born d e D (D.alice r a) (D.bob (T.port r i) b) else 0

def row (T : Table) (d e : ℕ) (D : Data) (r : ℕ) : ℝ :=
  (T.arity r : ℝ)⁻¹ * ∑ i ∈ range (T.arity r), incident T d e D r i

def score (T : Table) (d e : ℕ) (D : Data) : ℝ :=
  (T.tapes : ℝ)⁻¹ * ∑ t ∈ range T.tapes, row T d e D (T.draw t)

def Pass (T : Table) (q : ℝ) (d e : ℕ) (D : Data) : Prop :=
  (∀ r < T.rows, good d (ar T d D r)) ∧ (∀ v < T.vars, good e (br e D v)) ∧
  0 < tr d e D ∧ q * tr d e D < score T d e D

end LinearTest.Flat
