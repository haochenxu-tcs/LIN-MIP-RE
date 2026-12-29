import IndexedRealization
import SparseOpDeck
import IndexedSupport

/-!
# A sparse deck, arithmetic masks and the fixed structural checks

The three branches run on one alphabet. The length of the compiled
word depends on the fixed bounds, the field and the query offset set.
The count of distinct tests adds across the three branches.
-/

noncomputable section
namespace PZK.IndexedTape

open LinearTest LinearTest.ChartsRecovery LinearTest.Table8 LinearTest.Parity
  LinearTest.BitGame LinearTest.Test LinearTest.Words LinearTest.Atom SemidirectProduct
  PZK.SparseOp Finset
open scoped BigOperators Classical

variable {K F H B J : Type} {n m M p : ℕ} [Fact p.Prime]
  [Group F] [Fintype F] [Fintype K] [DecidableEq K] [Fintype B] [Fintype J]
  {P : Plan K F n}

namespace Plan.Model

def externalRep (U : P.Model H p M) :
    F →* Tag.Integral (Action p (action F M) (Key K)) Three :=
  inr.comp ((BitGame.act p (action F M) (P.paint U.book)).comp
    (inr.comp (MonoidHom.inr _ _)))

omit [Fintype F] in
theorem ext_eq (U : P.Model H p M) (g : F) :
    U.assign (ext K H g) = U.externalRep g := rfl

omit [Fintype F] in
theorem product (U : P.Model H p M) (g h : F) :
    U.accepts (.raw (mulWord (ext K H) g h)) := by
  apply raw_identity
  simp [mulWord,word,orient,U.ext_eq]

omit [Fintype F] in
theorem anchor (U : P.Model H p M) (a : Letter K F H) (g : F)
    (ha : U.assign a = U.externalRep g) :
    U.accepts (.raw (anchorWord a (ext K H g))) := by
  apply raw_identity
  simp [anchorWord,word,orient,ha,U.ext_eq]

theorem deck (U : P.Model H p M)
    (ι : Deck.Slot F B J m ↪ Bits (Deck.extra B J + m))
    (gen : B → F) (name : B → Letter K F H) (h k : J → Fin (2^m) → F)
    (ha : ∀ b, U.assign (name b) = U.externalRep (gen b))
    (x : Bits (Deck.extra B J + m)) :
    U.accepts (Deck.tape ι (Deck.entry (ext K H) gen name h k) x) := by
  unfold Deck.tape
  split
  · rename_i z
    rcases z.choose with ⟨b,g⟩ | ⟨b|j,i⟩
    · exact U.product _ _
    · exact U.anchor _ _ (ha b)
    · exact U.product _ _
  · exact raw_identity _ _ _ [] rfl

end Plan.Model

theorem mix_support {A : Type} {s t : ℕ} (u : Bits s → Test A) (v : Bits t → Test A) :
    (univ.image (Draw.mix u v)).card ≤ (univ.image u).card + (univ.image v).card := by
  have h : univ.image (Draw.mix u v) ⊆ univ.image u ∪ univ.image v := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    unfold Draw.mix
    dsimp only
    split
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  exact (card_le_card h).trans (card_union_le _ _)

private theorem bounded_mono {A : Type} {t : Test A} {n L n' L' : ℕ}
    (h : Test.Bounded n L t) (hn : n ≤ n') (hl : L ≤ L') :
    Test.Bounded n' L' t := by
  cases t with
  | raw w => exact le_trans h hl
  | mask l => exact ⟨h.1.trans hn,fun a ha => (h.2 a ha).trans hl⟩
  | second a b => exact ⟨h.1.trans hl,h.2.trans hl⟩

namespace Plan

def length (p L : ℕ) := max L (max 3 (BitGame.width p (Draw.width shifts + 1)))

variable (P) {s t : ℕ} (e : Bits t ≃ P.source.Ω)
  (ι : Deck.Slot F B J m ↪ Bits (Deck.extra B J + m))
  (gen : B → F) (name : B → Letter K F H) (h k : J → Fin (2^m) → F)
  (p) (v : Bits s → Test (Letter K F H))

def suite := Draw.mix v
  (Draw.mix (Deck.tape ι (Deck.entry (ext K H) gen name h k)) (P.fair e H p))

omit [Fintype K] [DecidableEq K] [Fact p.Prime] in
theorem suite_support :
    (univ.image (P.suite p e ι gen name h k v)).card ≤
      2^s + (2^(Deck.extra B J+m) + MixedTape.support P.source * 2^(n*101)) := by
  unfold suite
  refine (mix_support _ _).trans (Nat.add_le_add ?_ ((mix_support _ _).trans
    (Nat.add_le_add ?_ (P.fair_support _ _ _))))
  · exact card_image_le.trans (by rw [card_univ,bit_card])
  · exact card_image_le.trans (by rw [card_univ,bit_card])

omit [Fintype K] [DecidableEq K] [Fact p.Prime] in
theorem suite_bounded {L : ℕ} (hb : ∀ z, Test.Bounded (n*101) L (v z)) :
    ∀ z, Test.Bounded (n*101) (length p L) (P.suite p e ι gen name h k v z) := by
  refine Draw.mix_all (fun z => bounded_mono (hb z) le_rfl (le_max_left _ _))
    (Draw.mix_all ?_ ?_)
  · exact fun z => bounded_mono (Deck.bounded _ _ _ _ _ _ z) (Nat.zero_le _)
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun z => bounded_mono (P.fair_bounded e H p z) le_rfl
      ((le_max_right _ _).trans (le_max_right _ _))

variable [Fintype H]

def suiteGame (L : ℕ) :=
  Test.game p (n*101) (length p L) (P.suite p e ι gen name h k v) none

omit [DecidableEq K] in
theorem suite_arity (L : ℕ) :
    Game.ArityFour (P.suiteGame p e ι gen name h k v L) := Test.arity _ _ _ _ _

theorem suite_attained [NeZero M] {L : ℕ} (hb : ∀ z, Test.Bounded (n*101) L (v z))
    (hp : (2 : ZMod p) ≠ 0) (U : P.Model H p M)
    (ha : ∀ b, U.assign (name b) = U.externalRep (gen b))
    (hv : ∀ z, U.accepts (v z)) (hf : joint layout P.target M U.book = 0) :
    Game.attained (P.suiteGame p e ι gen name h k v L) :=
  U.attained hp _ (P.suite_bounded p e ι gen name h k v hb)
    (Draw.mix_all hv (Draw.mix_all (U.deck ι gen name h k ha) (U.fair hf e)))

end Plan

end PZK.IndexedTape
