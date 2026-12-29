import LinearTest.Pack
import LinearTest.BitsLE
import Mathlib.NumberTheory.Dioph

/-! # Bounded quantification over Diophantine sets and parallel arithmetic -/
namespace LinearTest.DPRM
open Dioph

def BoundedAll : Prop := ∀ {α : Type} [Fintype α] (f : (α → ℕ) → ℕ)
    (P : (α → ℕ) → ℕ → Prop), DiophFn f →
    Dioph (fun v : Option α → ℕ => P (v ∘ some) (v none)) →
    Dioph (fun v => ∀ i < f v, P v i)

def Fits (n b c v : ℕ) := BitsLE v ((c-1) * ones n b)
def base (k : ℕ) : ℕ := 2^(k+k+1)
def Small (n k v : ℕ) := Fits n (base k) (2^k) v
def Product (n k x y z : ℕ) : Prop :=
  ∀ i < n, digit (base k) z i = digit (base k) x i * digit (base k) y i

inductive Gate (ι : Type)
  | lit (a : ι) (n : ℕ)
  | plus (a b c : ι)
  | times (a b c : ι)
  | eq (a b : ι)

def Gate.Holds {ι : Type} (v : ι → ℕ) : Gate ι → Prop
  | .lit a n => v a = n
  | .plus a b c => v c = v a + v b
  | .times a b c => v c = v a * v b
  | .eq a b => v a = v b

end LinearTest.DPRM
