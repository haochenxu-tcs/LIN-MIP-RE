import Recovery.TimeHardwire
import UniformProof

/-! Direct positive coding of arbitrary binary program strings.
The input is little-endian. Its final high marker therefore comes last.
The same transducer also writes the external modulus in binary. -/
namespace LinearTest.Time

open Reduction Nat.Partrec

def marker : Template := ⟨[],fun b => [b],[true]⟩

theorem marker_output (w : Word) : marker.output w = w ++ [true] := by
  suffices h : w.flatMap marker.letter = w by
    simp only [Template.output,Template.body,h];rfl
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.flatMap_cons,ih];rfl

theorem marker_eval (w : Word) :
    marker.machine.eval (2*w.length+3) w =
      some (number (payload w),number (2^(w.length+1))) := by
  have h : (marker.output w).length + w.length + 2 ≤ 2*w.length + 3 := by
    rw [marker_output,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  rw [Template.correct marker w _ h,marker_output,number_payload,number_power]
  simp [Template.mark]

theorem marker_valid (w : Word) : Canonical (payload w) (number (payload w)) := by
  rw [number_payload]
  exact canonical_marker w

theorem serialize_iff (c : Code) :
    Table8.halts (payload (serialize c)) ↔ (c.eval 0).Dom := by
  change ((decodeProgram (programNumber c)).eval 0).Dom ↔ _
  rw [decode_programNumber]

end LinearTest.Time
