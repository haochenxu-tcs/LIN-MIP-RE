import Mathlib.NumberTheory.Dioph

/-! # Inclusion of the sets of binary digit positions -/
namespace LinearTest.DPRM

/-- Each set bit of x is also set in y. This is inclusion of supports,
independent of the choice of a word length. -/
def BitsLE (x y : ℕ) : Prop := ∀ i : ℕ, x.testBit i = true → y.testBit i = true

end LinearTest.DPRM
