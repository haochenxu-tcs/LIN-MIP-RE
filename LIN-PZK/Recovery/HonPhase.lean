import Recovery.HonGroup
import LinearTest.InternalSample

/-! Pair relations true in the actual integral tag. -/
noncomputable section
namespace LinearTest.Hon
open Test Words
variable {I : Type}

abbrev Equation (I : Type) := {x : W (Slot I) × W (Slot I) //
  word (Atom.orient (tag I)) x.1 = word (Atom.orient (tag I)) x.2}

def equations (E : Finset (Equation I)) : Internal.Equations (Slot I) :=
  (fun x : Equation I => x.val) '' (E : Set (Equation I))

end LinearTest.Hon
