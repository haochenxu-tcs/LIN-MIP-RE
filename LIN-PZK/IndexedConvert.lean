import IndexedCost
import ConvertMachine
import TypedSource

/-!
# Sampling one typed parity row from the actual input routines

The same clock pays for counting the compact tape, selecting its
native test and converting the result into the parity row. The row
names are the physical occurrence tape and slot or a singleton flag.
Variable names are strings over a fixed finite alphabet.
-/

noncomputable section
namespace PZK.Input.Index.Parameters
open LinearTest LinearTest.Parity Nat.Partrec Transducer
open scoped Classical
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

variable (P : Parameters) (u : Instance)

def record (x : Bits (P.fixed.tape u)) :
    TapeRecord (P.fixed.row u) (P.fixed.column u) × ℕ :=
  P.fixed.output u (P.choose u) (P.choose_eq u) x

theorem record_eq (x : Bits (P.fixed.tape u)) :
    (P.record u x).1 = P.fixed.records u x :=
  P.fixed.produced P.choose P.choose_eq u x

theorem requested_bits :
    (P.prepass u).1 + TestCost.extra P.p (width*101)
      (IndexedTape.Plan.length P.p (Dummy.size P.system)) = P.fixed.tape u := by
  rw [P.prepass_eq]
  rfl

variable (c : Code)

theorem total : ∃ a d : ℕ, ∀ x z, (P.prepass (instanceOfCode c x)).2 +
    (P.record (instanceOfCode c x) z).2 ≤ a * (x.length+1)^d :=
  P.fixed.machine_cost P.choose P.choose_eq (fun u => (P.prepass u).2) c (P.both_bounded c)

theorem record_emitted (x : Word) (z : Bits (P.tape c x)) :
    (P.record (instanceOfCode c x) z).1 = P.emitted c x z :=
  P.record_eq (instanceOfCode c x) z

end PZK.Input.Index.Parameters
