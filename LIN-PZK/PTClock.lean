import PTPublic
import PTTime

/-!
# Clocks for the public interface

These five environments contain exactly the inputs for the corresponding
operation. The word is counted separately. Numerical names use their full
wire widths. The grader reads two private index bits, a three-bit length,
at most four bits from Alice and one from Bob.
-/

noncomputable section
namespace Fast
open LinearTest Parity PZK PZK.Compiled
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option Elab.async false
set_option genSizeOf false
attribute [local irreducible] Compiled.Program.base Compiled.Program.row
local instance clockToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token

namespace Physical

structure RowArgs (aliceBits : Word → ℕ) where
  w : Word
  r : Fin (2^aliceBits w)

abbrev RowInput (V : Compiled.Program) := RowArgs V.aliceBits

def rowEnv (V : Compiled.Program) : Env where
  X := RowInput V
  word x := x.w
  input := fun f => SameArg f (fun x : RowInput V => x.r.val)

end Physical

open Physical

/-- The clock for each operation is uniform across all its inputs.
    The simulator receives the two names independently, with no promise
    that their joint probability is positive. -/
structure Clocks (V : Compiled.Program) : Prop where
  coins : Runs wordEnv V.randomness (fun _ => 0)
  sample : Runs (sampleEnv V)
    (fun x => let q := V.sample x.1 x.2; (q.sent, q.i.val))
    (fun x => V.randomness x.1)
  row : Runs (rowEnv V) (fun x => data V x.w x.r.val) (fun x => V.aliceBits x.w)
  grade : Runs (gradeEnv V)
    (fun x => V.grade x.w x.r.val x.i.val (List.ofFn x.a.2) x.b)
    (fun x => V.aliceBits x.w + 10)
  simulate : Runs (simEnv V)
    (fun x => V.simulate x.w x.r.val x.u.val x.z)
    (fun x => V.aliceBits x.w + V.bobBits x.w + 3)

private theorem baseSmall (V : Compiled.Program) (e : Env) :
    Small e (fun x => V.base (e.word x)) :=
  (Small.of_word V.count_bound).below (fun _ => Nat.lt_two_pow_self.le)

theorem PublicPT.clocks {V : Compiled.Program} (h : PublicPT V) : Clocks V := by
  constructor
  · exact h.tape_length.runs (.const 0)
  · exact h.sample.runs ((baseSmall V (sampleEnv V)).add (.const 10))
  · have hr : PT (rowEnv V) (fun x => x.r.val) := .arg SameArg.rfl
    exact (h.row hr).runs ((baseSmall V (rowEnv V)).add (.const 8))
  · exact h.grader.runs (((baseSmall V (gradeEnv V)).add (.const 8)).add (.const 10))
  · have hb := baseSmall V (simEnv V)
    exact h.simulator.runs (((hb.add (.const 8)).add (hb.add (.const 10))).add (.const 3))

end Fast

