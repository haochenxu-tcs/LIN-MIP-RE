import StrictLoop

/-! The concrete input transducer uses a fixed front and back and
    emits a fixed fragment for each bit of the word. -/
noncomputable section
namespace Strict
open Fast (Env Small SameArg)
open Bridge (Word W U B N Space cycle unary)
open Bridge.Lists
open scoped Classical BigOperators
set_option maxHeartbeats 800000
set_option Elab.async false

variable {e d : Env} {A : Type} [Code A] {n : e.X → ℕ}

open PZK.Input.Transducer
open Fast (inp)

theorem encoded (q : Encoder) (d : Env) :
    W d (fun x => q.output (d.word x)) := by
  have mid : W d (fun x => encode id ((d.word x).map q.piece)) := by
    apply (W.read d).box.mapWith (F:=id) (fun _ => q.piece)
    intro z t a ha
    exact W.recode (a:=a) (E:=fun b => [b]) (by intro u v; simp) ha q.piece
  have w : W d (fun x => (d.word x).flatMap q.piece) := by
    apply mid.joinList.congr
    intro x
    simp [List.flatMap_map,Function.comp_def]
  exact ((W.const q.front).append w).append (.const q.back)

theorem val_map (w : Word) : PZK.Binary.val w = PZK.stackNumber (w.map Bool.toNat) := by
  induction w with
  | nil => rfl
  | cons a w h =>
    change a.toNat + 2 * PZK.Binary.val w = a.toNat%2 + 2 * PZK.stackNumber (w.map Bool.toNat)
    rw [h,Nat.mod_eq_of_lt a.toNat_lt]

namespace PT
variable (e : Env) (c : Nat.Partrec.Code)

theorem length : PT e (fun x => (inp e c x).m) := by
  intro d p w _
  have h : N d (fun x => (e.word (p x)).length) :=
    U.bin (((W.read d).congr fun y => (w y).symm).wordLen)
  exact N.add (N.const (3 * sizeOf c + 13)) (N.mul (N.const 60) h)

theorem program : PT e (fun x => (inp e c x).E) := by
  intro d p w _
  apply (encoded (PZK.Input.Transducer.program c) d).value.congr
  intro y
  simp only [val_map,program_number,← w]
  rfl

end PT
end Strict
