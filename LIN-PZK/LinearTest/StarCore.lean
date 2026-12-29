import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mixed Heisenberg stars, P Lemma 4.1 -/
noncomputable section
namespace LinearTest.Star
open Finset
open scoped BigOperators Classical
abbrev W (V : Type) (p : ℕ) := V × ZMod p × V
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def row (a : V) (x : W V p) : W V p := (x.1+a,x.2)
def line (b : ZMod p) (x : W V p) : W V p := (x.1,x.2.1+b,x.2.2+b • x.1)

def Row (F : W V p → ZMod p) : Prop :=
  ∀ (a b : V) x, F (row a (row b x)) - F (row a x) - F (row b x) + F x = 0

def Line (F : W V p → ZMod p) : Prop :=
  ∀ (a b : ZMod p) x, F (line a (line b x)) - F (line a x) - F (line b x) + F x = 0

variable {Ω : Type}
def nz (a : ZMod p) : ℝ := if a = 0 then 0 else 1
def cost [Fintype Ω] (f : Ω → ZMod p) : ℝ := 𝔼 x, nz (f x)

end LinearTest.Star
