import StrictLoop
import ListSample
import Columns

/-! Resampling and finite column programs on typed stack registers. -/
noncomputable section
namespace Strict
open Fast (Env)
open Bridge (Word W N)
open Bridge.Lists
open Code (enc)
open scoped Classical
set_option maxHeartbeats 700000
set_option Elab.async false

namespace PT
variable {e : Env} {A C : Type} [Code A] [Code C]

theorem bitsList [DecidableEq A] {xs : e.X → List A} (h : PT e xs) :
    PT e (fun x => PZK.ResampleList.bits (xs x)) := by
  intro d p w i
  exact W.bitsList (xs:=xs ∘ p) Code.inj (h d p w i)

theorem resample [DecidableEq A] {xs : e.X → List A} (h : PT e xs)
    {a : e.X → A} {j : e.X → ℕ} (ha : PT e a) (hj : PT e j) :
    PT e (fun x => PZK.ResampleList.lookup (xs x) (a x) (j x)) := by
  intro d p w i
  exact W.resample (xs:=xs ∘ p) (d:=a ∘ p) (i:=j ∘ p)
    Code.inj (h d p w i) (ha d p w i) (hj d p w i)

theorem columns (q : LinearTest.Time.Program A C)
    {n : e.X → ℕ} {f : ∀ x, Fin (n x) → A}
    (h : PT e (fun x => List.ofFn (f x))) :
    PT e (fun x => List.ofFn (q.eval (n x) (f x))) := by
  intro d p w i
  exact W.columns q (n:=n ∘ p) (f:=fun x => f (p x)) Code.inj enc (h d p w i)

end PT
end Strict

