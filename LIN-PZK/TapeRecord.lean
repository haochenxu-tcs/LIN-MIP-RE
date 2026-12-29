/-! # Local rows over arbitrary typed alphabets -/
namespace PZK

structure TapeRecord (R V : Type) where
  name : R
  label : Fin 4 → V
  single : Bool
  rhs : Bool

def TapeRecord.arity {R V : Type} (s : TapeRecord R V) : Nat :=
  if s.single then 1 else 4

end PZK
