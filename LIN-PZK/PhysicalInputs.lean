import Words

/-! External arguments to a polynomial-time stack program. Only the
initial low-order prefixes of the two integer arguments are available. -/
namespace Bridge
open Fast LinearTest

def inputs (C D : ℕ) : Env where
  X := PolyStack.Input
  word x := x.1
  input := fun g =>
    SameArg g (fun x : PolyStack.Input => PolyStack.lowBits (PolyStack.budget C D x.1) x.2.1) ∨
    SameArg g (fun x : PolyStack.Input => PolyStack.lowBits (PolyStack.budget C D x.1) x.2.2)

end Bridge
