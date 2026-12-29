import PTView
import StrictResidue

/-! Uniform access to the address list of the sparse multiplication sampler. -/
noncomputable section
namespace Strict.PT
open Fast (Env Small SameArg inp view view_incl view_ext view_alphabet)
open LinearTest PZK PZK.Input PZK.Input.Index PZK.Input.Index.Multiply
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

variable (e : Env) (c : Nat.Partrec.Code)
  {i : ∀ x, Pos (inp e c x)} {d : ∀ x, Digit (inp e c x)}

theorem identity (a b : Fin 3) :
    PT e (fun x => ((1 : PZK.Input.Index.Group (inp e c x)).val a b).val) := by
  have hi := placement e c (j := fun _ => 0) (.const 0) a b
  exact hi.congr fun _ => by rw [AddressGroup.φ_zero]

theorem placeDigit (hd : PT e (fun x => (d x).val)) (a b : Fin 3) :
    PT e (fun x => ((dig (inp e c x) (d x)).2.val a b).val) :=
  placement e c (j := fun x => AddressDigits.address (d x)) hd a b

theorem coordinate (hi : PT e (fun x => (i x).val)) (t : Fin 19) :
    PT e (fun x => ((Input.actual (inp e c x).E (i x) t : Digit (inp e c x))).val) :=
  Reg.cast (actual e c (j := i) hi t) (side e c)

theorem lowCoord (hi : PT e (fun x => (i x).val)) :
    PT e (fun x => (AddressDigits.digit (i x) 0).val) :=
  (coordinate e c (i := i) hi (Input.pos 0)).congr (fun x => by
    rw [Input.actual_pos,ZMod.natCast_zmod_val])

theorem instruction (hi : PT e (fun x => (i x).val)) (q : Budget.Request) (a b : Fin 3) :
    PT e (fun x => ((Budget.meaning (inp e c x) (i x) q).val a b).val) := by
  cases q with
  | one => exact identity e c a b
  | position => exact placement e c (j := i) hi a b
  | coordinate t => exact placeDigit e c (coordinate e c (i := i) hi t) a b
  | increment =>
    refine placeDigit e c (d := fun x => AddressDigits.digit (i x) 0 + 1) ?_ a b
    have hl : Reg e (m := fun x => (inp e c x).L) (fun x => AddressDigits.digit (i x) 0) :=
      lowCoord e c (i := i) hi
    exact hl.add (Reg.one (side e c)) (side e c)

theorem address (j : ListKey) {i : ∀ x, Fin (Address.count (inp e c x).m)}
    (hi : PT e (fun x => (i x).val)) (a b : Fin 3) :
    PT e (fun x => ((addresses (inp e c x) j (i x)).val a b).val) := by
  let t := fun x => Fin.cast (inp e c x).count_eq (i x)
  refine (instruction e c (i := t) hi (Budget.request j.1 j.2) a b).congr ?_
  intro x
  rw [Budget.request_eq]
  rfl

end Strict.PT
