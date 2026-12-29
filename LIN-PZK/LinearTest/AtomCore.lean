import LinearTest.HilbertSchmidt
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite center atoms and unnormalized transport errors (P 2.3, E 6.3)
An atom of rank r contributes r individual points. The first coordinate
of a coupling is the target. All masses are in units of matrix rank.
-/
noncomputable section
namespace LinearTest.Atom
open Matrix Finset
open scoped BigOperators Classical
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Pt (r : A → ℕ) := Σ a, Fin (r a)
abbrev U (r : A → ℕ) := ↥(unitaryGroup (Pt r) ℂ)
def signs (s : A → Bool) (a : A) : ℂ := if s a then 1 else -1
def Small (f : A → ℂ) : Prop := ∀ a, ‖f a‖ ≤ 1
def flip (m : A → A → ℝ) : A → A → ℝ := fun b a => m a b
structure Coupling (r : A → ℕ) (m : A → A → ℝ) : Prop where
  nn : ∀ b a, 0 ≤ m b a
  row : ∀ b, ∑ a, m b a = (r b : ℝ)
  col : ∀ a, ∑ b, m b a = (r a : ℝ)

def Cost (m : A → A → ℝ) (f g : A → ℂ) : ℝ :=
  ∑ b, ∑ a, m b a * ‖f a - g b‖^2

def Hit (r : A → ℕ) (m : A → A → ℝ) (b a : A) : Prop :=
  (r b : ℝ) < 2 * m b a ∧ (r a : ℝ) < 2 * m b a

def lost (r : A → ℕ) (m : A → A → ℝ) : ℝ :=
  ∑ b, ∑ a, if Hit r m b a then 0 else m b a

variable {r : A → ℕ}

def Same (x y : Pt r) : Prop := x.2.val = y.2.val
def SumErr (σ : Equiv.Perm (Pt r)) (f g : A → ℂ) : ℝ :=
  ∑ x, ‖f x.1 - g (σ x).1‖^2
def Miss (σ : Equiv.Perm (Pt r)) : ℝ :=
  ((univ.filter fun x => ¬Same x (σ x)).card : ℝ)

def diagA (r : A → ℕ) (f : A → ℂ) : Matrix (Pt r) (Pt r) ℂ :=
  diagonal fun x => f x.1
def weights (V : U r) (b a : A) : ℝ :=
  ∑ i : Fin (r b), ∑ j : Fin (r a), ‖V.val ⟨b,i⟩ ⟨a,j⟩‖^2

def NearSigns (V : U r) (ε : ℝ) : Prop :=
  ∀ s : A → Bool, ∃ g : A → ℂ, ‖V.val * diagA r (signs s) - diagA r g * V.val‖^2 ≤ ε

end LinearTest.Atom
