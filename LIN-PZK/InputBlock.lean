import InputDeck
import IndexedTagged

/-!
# Combining fixed checks with the sparse multiplication and arithmetic checks

A block has a fixed number of random bits. It supplies the anchor names
for generator tests, and admits an honest interpretation together with
every perfect table family.
-/

noncomputable section
namespace PZK.Input.Index
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Table8
  SparseOp Multiply Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

structure Block (H : Type) (p L s : ℕ) [Fact p.Prime] where
  v : ∀ w, Bits s → Test (IndexedTape.Letter Key (Group w) H)
  name : ∀ w, Generator → IndexedTape.Letter Key (Group w) H
  bounded : ∀ w z, Test.Bounded (width*101) L (v w z)
  realize : ∀ (w : Instance) (M : ℕ) [NeZero M] (f : Tape.Tables layout (plan w).target M),
    1024 ∣ M → ∃ U : (plan w).Tagged H p M, U.book = f ∧
      (∀ b, U.assign (name w b) = U.externalRep (gen w b)) ∧ ∀ z, U.accepts (v w z)

namespace Block
variable {H : Type} {p L s : ℕ} [Fact p.Prime] (D : Block H p L s)

def tests (w : Instance) := (plan w).suite p (coins w) (slots w) (gen w) (D.name w)
  (addresses w) (factors w) (D.v w)

theorem support (w : Instance) :
    TestResample.m (D.tests w) ≤
    (2^s + (2^(Deck.extra Generator ListKey) + 16 * 2^(width*101))) * Address.count w.m := by
  refine ((plan w).suite_support p (coins w) (slots w) (gen w) (D.name w)
    (addresses w) (factors w) (D.v w)).trans ?_
  rw [Nat.add_mul,Nat.add_mul, pow_add 2 (Deck.extra Generator ListKey)]
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (by have := Address.count_bound w.m; omega))
    (Nat.add_le_add le_rfl ?_)
  rw [mul_right_comm 16,w.count_eq]
  exact Nat.mul_le_mul_right _ (mixture_support w)

def suite : Suite H (width*101) (IndexedTape.Plan.length p L) where
  t w := s + ((Deck.extra Generator ListKey + depth w) + (random w + width*101) + 1) + 1
  v := D.tests
  bounded w := (plan w).suite_bounded p (coins w) (slots w) (gen w) (D.name w)
    (addresses w) (factors w) (D.v w) (D.bounded w)
  sparse := ⟨_,by positivity,D.support⟩

theorem perfect [Fintype H] (h2 : (2 : ZMod p) ≠ 0) (w : Instance) (hw : Halt w.E) :
    Game.attained (D.suite.parity p w) := by
  obtain ⟨M,i,f,hm,_,hf⟩ := Index.perfect w hw 1 one_pos
  obtain ⟨U,rfl,ha,hv⟩ := D.realize w M f hm
  have h : ∀ y, U.accepts (D.tests w y) :=
    Draw.mix_all hv (Draw.mix_all
      (U.deck (slots w) (gen w) (D.name w) (addresses w) (factors w) ha)
      (U.fair hf (coins w)))
  refine U.attained h2 _ (TestResample.bounded _ (D.suite.bounded w)) ?_
  intro z
  obtain ⟨y,hy⟩ := TestResample.member (D.suite.v w) z
  rw [hy]
  exact h y

end Block
end PZK.Input.Index
