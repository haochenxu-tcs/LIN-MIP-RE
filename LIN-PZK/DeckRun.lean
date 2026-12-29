import DeckCells
import AddressRuntime

/-!
# The sparse multiplication sampler with all address costs included

The generator numbering, list-key numbering and the names of the
generator anchors are fixed finite tables. Reads of those tables
have unit cost. Group elements use nine residue registers. The data
depending on the input are the enumeration, the explicit address
lists, the greedy matching and the selector bits.
-/

noncomputable section
namespace PZK.Input.Index.Budget
open LinearTest LinearTest.Parity Multiply SparseOp
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option Elab.async false

def deckRun (w : Instance) (H : Type) (name : Generator → IndexedTape.Letter Key (Group w) H)
    (z : Bits (Deck.extra Generator ListKey + depth w)) :
    Test (IndexedTape.Letter Key (Group w) H) × ℕ :=
  DeckWork.run addressRun w H name z

theorem deckRun_eq (w : Instance) (H : Type)
    (name : Generator → IndexedTape.Letter Key (Group w) H)
    (z : Bits (Deck.extra Generator ListKey + depth w)) :
    (deckRun w H name z).1 = Deck.tape (slots w)
      (Deck.entry (IndexedTape.ext Key H) (gen w) name (addresses w) (factors w)) z :=
  DeckWork.run_eq addressRun addressRun_eq w H name z

theorem deckRun_le :
    ∃ k d : ℕ, ∀ (w : Instance) (H : Type)
      (name : Generator → IndexedTape.Letter Key (Group w) H) z,
      (deckRun w H name z).2 ≤ k*(w.m+1)^d := by
  obtain ⟨a,d,ha⟩ := addressRun_le
  exact DeckWork.run_le addressRun ha

end PZK.Input.Index.Budget
