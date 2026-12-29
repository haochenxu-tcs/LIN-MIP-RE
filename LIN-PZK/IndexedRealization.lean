import IndexedLift
import LinearTest.DrawHonest

/-!
# A common honest assignment for the indexed tests

The auxiliary slots take arbitrary invertible linear maps. In particular
they can carry the anchors and the shears. The chart and bit letters and
the identity-based vector are the same in all tests.
-/
noncomputable section
namespace PZK.IndexedTape

open LinearTest LinearTest.ChartsRecovery LinearTest.Table8
  LinearTest.Parity LinearTest.BitGame LinearTest.Test LinearTest.Words
  LinearTest.Atom SemidirectProduct
open scoped BigOperators Classical

abbrev Raw (K F H : Type) := BitGame.Letter (Motion F) (Key K) H

def ext (K H : Type) {F : Type} (g : F) : Letter K F H := some (.inl (.inr g))
def native (K H : Type) {F : Type} (s : Draw.Ground 8) : Letter K F H :=
  some (.inl (.inl s))
def extra (K F : Type) {H : Type} (a : Three × H) : Letter K F H := some (.inr (.inr a))

namespace Plan

variable {K F H : Type} {n M p : ℕ} [Fact p.Prime] [Group F]
  (P : Plan K F n)

abbrev Aux (K F H : Type) [Group F] (p M : ℕ) [Fact p.Prime] :=
  Three × H → Action p (action F M) (Key K)

structure Model (H : Type) (p M : ℕ) [Fact p.Prime] where
  book : Tape.Tables layout P.target M
  aux : Aux K F H p M

namespace Model
variable {P} [Fintype K] [DecidableEq K] (U : P.Model H p M)

def linear : Raw K F H → Action p (action F M) (Key K)
  | .inr (.inr a) => U.aux a
  | j => names p (action F M) (P.paint U.book) (motion F) (fun _ _ => 0) j

def assign := BitGame.assign U.linear

def accepts :=
  DualHonest (lin p (action F M) (Key K))
    (Signal.vector p (action F M) (fun x => x.2 = 1) (Key K)) U.assign

theorem raw (w : W (Raw K F H)) (h : word (orient U.linear) w = 1) :
    U.accepts (.raw (up w)) := by
  apply raw_identity
  rw [assign,up_tag,h,map_one]

theorem motion_eval (w : W (Motion F)) :
    word (orient U.linear) (moves (Key K) H w) =
      BitGame.act p (action F M) (P.paint U.book) (inr (word (orient (motion F)) w)) := by
  refine Eq.trans ?_ (moves_eval (E := H) p (action F M) (P.paint U.book) (motion F)
    (fun _ _ => 0) w)
  apply Draw.word_agree
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  rfl

theorem relation (w : W (Motion F)) (h : word (orient (motion F)) w = 1) :
    U.accepts (emit p (.relation w)) := by
  apply U.raw
  rw [U.motion_eval,h,map_one,map_one]

theorem stabilizer (w : W (Motion F)) (h : (word (orient (motion F)) w).2 = 1) :
    U.accepts (emit p (.stabilizer w)) := by
  apply Test.fixed _ _ _ none rfl _ (up_external _ _)
  rw [up_proj,U.motion_eval]
  have he : word (orient (motion F)) w = ((word (orient (motion F)) w).1,1) :=
    Prod.ext rfl h
  rw [he]
  exact P.internal_fixed p U.book _

theorem order : U.accepts (emit p .order) :=
  order_word _ _ _ none rfl
    (Signal.nonzero p (action F M) (fun x => x.2 = 1) (Key K) ⟨(0,1),rfl⟩)

theorem auxiliary (i : Three) (a : H) :
    word (orient U.linear) (root (Motion F) (Key K) i a) = U.aux (i,a) := by
  rw [BitGame.root,word,word,mul_one]; rfl

theorem addition (i : Three) (a b c : H)
    (h : U.aux (i,a) * U.aux (i,b) = U.aux (i,c)) :
    U.accepts (emit p (.addition i a b c)) := by
  apply U.raw
  rw [addWord,MarkerWord.append,MarkerWord.append,inv_eval,U.auxiliary,U.auxiliary,
    U.auxiliary,h,mul_inv_cancel]

theorem difference (i : Three) (a b : H)
    (S T : Entry p (action F M) (Key K))
    (ha : U.aux (i,a) = shear p (action F M) i S)
    (hb : U.aux (i,b) = shear p (action F M) i T) :
    U.accepts (emit p (.difference i a b)) := by
  refine ⟨up_external _ _,up_external _ _,?_⟩
  rw [assign,up_proj,up_proj,U.auxiliary,U.auxiliary,ha,hb,shear_diff]
  rfl


set_option maxHeartbeats 500000 in
theorem port_eval (w : W (Motion F)) (j : Key K) :
    word (orient U.linear) (port H w j) =
    translated p (action F M) (P.paint U.book) (word (orient (motion F)) w) j := by
  rw [port,MarkerWord.append,MarkerWord.append,inv_eval,U.motion_eval,
    word,word,mul_one,translated,Tag.Bits.originalPort,map_mul,map_mul,map_inv,map_inv]
  rfl

theorem query [NeZero M] (h : joint layout P.target M U.book = 0)
    (a : P.source.Ω) (s : Bits (P.bit.ar a)) : U.accepts (emit p (P.check a s)) := by
  have ok := P.honest_query p U.book (H := H) (fun _ _ => 0) h a s
  unfold check at ok ⊢
  rw [emit] at ok ⊢
  split
  · exact raw_identity _ _ _ [] rfl
  next bad =>
    rw [if_neg bad,passes,DualHonest] at ok
    refine ⟨?_,?_⟩
    · intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact up_external _ _
    · simpa only [assign,honest,Test.ports,portsOf,List.map_ofFn,Function.comp_def,up_proj,
        U.port_eval,BitGame.port_eval] using ok.2

theorem fair [NeZero M] (h : joint layout P.target M U.book = 0)
    {t : ℕ} (e : Bits t ≃ P.source.Ω) (z : Bits (t+n*101)) : U.accepts (P.fair e H p z) :=
  U.query h _ _

theorem attained [Fintype F] [Fintype H] [NeZero M] (hp : (2 : ZMod p) ≠ 0)
    {N L t : ℕ} (v : Bits t → Test (IndexedTape.Letter K F H))
    (hb : ∀ z, Test.Bounded N L (v z)) (hv : ∀ z, U.accepts (v z)) :
    Game.attained (Test.game p N L v none) := by
  letI : Finite (Base (action F M) (Key K)) := Tag.Bits.finite_sample _
  exact dual_attained _ _ U.assign N L v none hb hp
    (Signal.nonzero p (action F M) (fun x => x.2 = 1) (Key K) ⟨(0,1),rfl⟩) rfl hv

end Model
end Plan
end PZK.IndexedTape
