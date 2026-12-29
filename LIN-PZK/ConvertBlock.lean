import ConvertModels
import ConvertAlphabet
import TestRun
import InputComputation

/-!
# Complete local records for the compressed indexed suite

One test is received in columns. The same finite-state parity converter
serves every instance. Its cost is charged separately from preparing
and sampling the test.
-/

noncomputable section
namespace PZK.Input.Index.Block
open LinearTest LinearTest.Parity LinearTest.Time LinearTest.Time.Encode
  PZK.SparseOp PZK.Input.Index.Multiply
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

variable {H : Type} [Fintype H] {p L s : ℕ} [Fact p.Prime] (D : Block H p L s) (w : Instance)

def records := Convert.onBits p (D.alphabet w) (TestResample.compact (D.tests w)) none
  (TestResample.bounded _ (D.suite.bounded w))

def models : TapeRecord.Models (D.records w) (D.suite.parity p w) :=
  Convert.models p (D.alphabet w) (TestResample.compact (D.tests w)) none
    (TestResample.bounded _ (D.suite.bounded w))

omit [Fintype H] in
theorem compressed_le : D.compressed w ≤ D.suite.t w + 1 :=
  (TestRun.tape_bounds (D.tests w)).2.2.1

def cost (x : Bits (D.compressed w + TestCost.extra p (width*101)
    (IndexedTape.Plan.length p L))) :=
  let b := WordGame.bits (cap p (width*101) (IndexedTape.Plan.length p L))
  let u := Convert.tapeEquiv p (D.compressed w) (width*101) (IndexedTape.Plan.length p L) x
  (Convert.execute (Nat.succ_pos _)
    (conversion p (Symbols H) (width*101) (IndexedTape.Plan.length p L) b) u
    (feed p (D.alphabet w) (TestResample.compact (D.tests w)) none
      (TestResample.bounded _ (D.suite.bounded w)) u)).2

theorem cost_eq (x) : D.cost w x = 4 * (span p (D.compressed w) + 1) :=
  Convert.clock p (D.alphabet w) (TestResample.compact (D.tests w)) none
    (TestResample.bounded _ (D.suite.bounded w))
    (Convert.tapeEquiv p (D.compressed w) (width*101) (IndexedTape.Plan.length p L) x)

theorem cost_le : ∃ C : ℕ, ∀ u x, D.cost u x ≤ C + 68 * u.m := by
  refine ⟨4 * (s + Deck.extra Generator ListKey + width*101 + Encode.slots p + 27),?_⟩
  intro u x
  rw [D.cost_eq]
  have hl := D.compressed_le u
  have hu := level_upper u.m
  change D.compressed u ≤ s + ((Deck.extra Generator ListKey + 8*Address.level u.m)
    + (4 + 9*Address.level u.m + width*101) + 1) + 1 + 1 at hl
  unfold span
  omega

end PZK.Input.Index.Block
