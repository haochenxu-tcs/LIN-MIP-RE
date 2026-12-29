import LinearTest.BitTable
import Mathlib.Data.Nat.Pairing

/-! Fixed finite expressions over the output of a clocked row sampler.
Each arithmetic node takes polynomial time in the bit lengths of its inputs.
The expression trees and the finite lookup table are independent of x. -/
namespace PZK
open LinearTest.Game

inductive Expr
  | lit (n : ℕ)
  | row
  | col (i : Fin 4)
  | pair (a b : Expr)
  | low (a b : Expr)
  | high (a b : Expr)

def Expr.eval (r : ℕ) (c : Fin 4 → ℕ) : Expr → ℕ
  | .lit n => n
  | .row => r
  | .col i => c i
  | .pair a b => Nat.pair (a.eval r c) (b.eval r c)
  | .low a b => min (a.eval r c) (b.eval r c)
  | .high a b => max (a.eval r c) (b.eval r c)

structure Plan where
  name : Expr
  label : Fin 4 → Expr
  single : Bool
  rhs : Bool

abbrev Table := Fin 5 → Bool → Fin 256 → Plan

structure Record where
  name : ℕ
  label : Fin 4 → ℕ
  single : Bool
  rhs : Bool

def Plan.run (p : Plan) (r : ℕ) (c : Fin 4 → ℕ) : Record :=
  ⟨p.name.eval r c, fun i => (p.label i).eval r c, p.single, p.rhs⟩

def columns (G : LCS) (r : Fin G.rows) (i : Fin 4) : ℕ :=
  if h : i.val < G.arity r then (G.port r ⟨i.val,h⟩).val else 0

def readRow (T : Table) (G : LCS) (h : ArityFour G) (j : ℕ) : Record :=
  let r := G.draw fun i => LinearTest.Flat.bits (j/256) i.val
  (T ⟨G.arity r, Nat.lt_succ_of_le (h r)⟩ (G.rhs r)
    ⟨j%256,Nat.mod_lt _ (by decide)⟩).run r.val (columns G r)

end PZK
