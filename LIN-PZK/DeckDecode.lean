import GroupEnumerate
import TestResample

/-! Inverse mixed-radix decoding of a sparse multiplication tape. -/
noncomputable section
namespace PZK.AddressGroup
open LinearTest LinearTest.Parity SparseOp.Deck

variable (B J : Type) [Fintype B] [Fintype J] (m d : ℕ)

def slotRead (z : Bits (extra B J + d)) : Option (Slot (Draw.GroupAt m) B J d) :=
  let i := TestResample.index _ z
  if h : i.val < slotCount B J m d then some ((order B J m d).symm ⟨i.val,h⟩) else none

variable (hc : Fintype.card (Draw.GroupAt m) = 168 * 2^d)
include hc

theorem slotRead_put (i : Slot (Draw.GroupAt m) B J d) :
    slotRead B J m d (placeSlots B J m d hc i) = some i := by
  let k := order B J m d i
  have he : TestResample.index _ (placeSlots B J m d hc i) =
      Fin.castLE (fits B J m d hc) k := by
    apply (TestResample.index _).symm.injective
    rw [Equiv.symm_apply_apply]
    rfl
  unfold slotRead
  dsimp only
  rw [he,dif_pos (show (Fin.castLE (fits B J m d hc) k).val < _ from k.isLt)]
  exact congrArg some ((order B J m d).symm_apply_apply i)

theorem slotRead_get (z : Bits (extra B J + d)) {i}
    (hi : slotRead B J m d z = some i) : placeSlots B J m d hc i = z := by
  let k := TestResample.index _ z
  unfold slotRead at hi
  dsimp only at hi
  split at hi
  · rename_i h
    obtain rfl := Option.some.inj hi
    have he : Fin.castLE (fits B J m d hc)
        (order B J m d ((order B J m d).symm ⟨k.val,h⟩)) = k := by
      rw [Equiv.apply_symm_apply]
      rfl
    change (Flat.bitsEquiv _).symm (Fin.castLE (fits B J m d hc)
      (order B J m d ((order B J m d).symm ⟨k.val,h⟩))) = _
    rw [he]
    exact (TestResample.index _).symm_apply_apply z
  · contradiction

theorem slotRead_tape {I : Type} (w : Slot (Draw.GroupAt m) B J d → Test.W I)
    (z : Bits (extra B J + d)) :
    Test.raw ((slotRead B J m d z).elim [] w) = tape (placeSlots B J m d hc) w z := by
  cases h : slotRead B J m d z with
  | some i =>
    have he := slotRead_get B J m d hc z h
    rw [← he,tape_slot]
    rfl
  | none =>
    have hn : ¬ ∃ i, placeSlots B J m d hc i = z := by
      rintro ⟨i,rfl⟩
      rw [slotRead_put] at h
      contradiction
    rw [tape,dif_neg hn]
    rfl

end PZK.AddressGroup
