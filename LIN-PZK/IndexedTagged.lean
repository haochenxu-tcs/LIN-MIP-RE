import IndexedDeck

/-!
# Allow phase-tag values on the reserved auxiliary names

The ports in the arithmetic checks never read a reserved auxiliary name.
Their common signal and paint can therefore coexist with an arbitrary
assignment of integral phase tags to those names.
-/

noncomputable section
namespace PZK.IndexedTape
open LinearTest LinearTest.ChartsRecovery LinearTest.Table8 LinearTest.Parity
  LinearTest.BitGame LinearTest.Test LinearTest.Words LinearTest.Atom SemidirectProduct
  PZK.SparseOp Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option Elab.async false

variable {K F H B J : Type} {n m M p : ℕ} [Fact p.Prime] [Group F]
  [Fintype K] [DecidableEq K] (P : Plan K F n)

namespace Plan
abbrev TagValue (K F : Type) [Group F] (p M : ℕ) [Fact p.Prime] :=
  Tag.Integral (Action p (action F M) (Key K)) Three

structure Tagged (H : Type) (p M : ℕ) [Fact p.Prime] where
  book : Tape.Tables layout P.target M
  aux : Three × H → TagValue K F p M

namespace Tagged
variable {P} (U : P.Tagged H p M)

def canonical : P.Model H p M := ⟨U.book,fun _ => 1⟩

def assign : Letter K F H → TagValue K F p M
  | some (.inr (.inr a)) => U.aux a
  | j => U.canonical.assign j

def accepts :=
  DualHonest (lin p (action F M) (Key K))
    (Signal.vector p (action F M) (fun x => x.2 = 1) (Key K)) U.assign

private theorem read_agree {A : Type} [Group A] (f : TagValue K F p M → A)
    (w : W (Motion F)) (j : Key K) :
    word (orient (fun t => f (U.assign t))) (up (port H w j)) =
      word (orient (fun t => f (U.canonical.assign t))) (up (port H w j)) := by
  apply Draw.word_agree
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
      rfl
    · obtain rfl := List.mem_singleton.mp hx
      rfl
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    rfl

theorem query [NeZero M] (h : joint layout P.target M U.book = 0)
    (a : P.source.Ω) (s : Bits (P.bit.ar a)) : U.accepts (emit p (P.check a s)) := by
  have ok := U.canonical.query h a s
  have hw (w : W (Motion F)) (j : Key K) :
      word (orient U.assign) (up (port H w j)) =
      word (orient U.canonical.assign) (up (port H w j)) := U.read_agree id w j
  have hp (w : W (Motion F)) (j : Key K) :
      word (orient (projected U.assign)) (up (port H w j)) =
      word (orient (projected U.canonical.assign)) (up (port H w j)) :=
    U.read_agree (fun a => a.right) w j
  unfold check at ok ⊢
  rw [emit] at ok ⊢
  split
  · exact raw_identity _ _ _ [] rfl
  next bad =>
    rw [if_neg bad,Model.accepts,DualHonest] at ok
    refine ⟨?_,?_⟩
    · intro v hv
      have hr := ok.1 v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      simp only [External,hw,hp]
      exact hr
    · simpa only [Test.ports,portsOf,List.map_ofFn,Function.comp_def,hp] using ok.2

theorem fair [NeZero M] (h : joint layout P.target M U.book = 0)
    {t : ℕ} (e : Bits t ≃ P.source.Ω) (z : Bits (t+n*101)) : U.accepts (P.fair e H p z) :=
  U.query h _ _

def externalRep := U.canonical.externalRep
theorem ext_eq (g : F) : U.assign (ext K H g) = U.externalRep g := rfl

theorem product (g h : F) : U.accepts (.raw (mulWord (ext K H) g h)) := by
  apply raw_identity
  simp [mulWord,word,orient,U.ext_eq]

theorem anchor (a : Letter K F H) (g : F) (ha : U.assign a = U.externalRep g) :
    U.accepts (.raw (anchorWord a (ext K H g))) := by
  apply raw_identity
  simp [anchorWord,word,orient,ha,U.ext_eq]

variable [Fintype F] [Fintype B] [Fintype J]

theorem deck (ι : Deck.Slot F B J m ↪ Bits (Deck.extra B J + m))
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

theorem attained [Fintype H] [NeZero M] (hp : (2 : ZMod p) ≠ 0)
    {N L t : ℕ} (v : Bits t → Test (IndexedTape.Letter K F H))
    (hb : ∀ z, Test.Bounded N L (v z)) (hv : ∀ z, U.accepts (v z)) :
    Game.attained (Test.game p N L v none) := by
  letI : Finite (Base (action F M) (Key K)) := Tag.Bits.finite_sample _
  exact dual_attained _ _ U.assign N L v none hb hp
    (Signal.nonzero p (action F M) (fun x => x.2 = 1) (Key K) ⟨(0,1),rfl⟩) rfl hv

end Tagged
end Plan
end PZK.IndexedTape
