import Recovery.TimeNative

/-! # The two-reflection representation and fixed marker branch -/
noncomputable section
namespace LinearTest.Time.Encode
open Parity ReflectWord
open scoped MatrixGroups

abbrev Ref (I : Type) (p : ℕ) := Letter (ReflectSL.Index I p)

variable {A I : Type} {n L m : ℕ} (f : I → A) (p : ℕ)

def letter : Ref I p → Ref A p :=
  Option.map fun z => (Sum.map f id z.1,z.2)

def injectLetter (hm : 0 < m) (φ : I ↪ Bus A m) : Ref I p ↪ Bus (Ref A p) m where
  toFun x k := letter (symbol φ k) p x
  inj' := by
    letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    intro x y h
    have e : ∀ k, letter (symbol φ k) p x = letter (symbol φ k) p y := congrFun h
    rcases x with _|⟨u|u,a⟩ <;> rcases y with _|⟨v|v,b⟩ <;>
      simp [letter,forall_and,symbol_exact φ] at e ⊢
    all_goals exact e

theorem emit_lift (v : Test.W I) :
    (emit (v.map (ReflectSL.lift p))).map (letter f p) =
    emit ((word f v).map (ReflectSL.lift p)) := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    change (expand (ReflectSL.lift p z) ++ emit (v.map (ReflectSL.lift p))).map
      (letter f p) = expand (ReflectSL.lift p (entry f z)) ++ emit ((word f v).map (ReflectSL.lift p))
    rw [List.map_append,ih]
    rcases z with ⟨i,_|_⟩ <;> rfl

theorem emit_mark (y : I) (g : SL(2,ZMod p)) :
    (emit (ReflectSL.mark p y g)).map (letter f p) = emit (ReflectSL.mark p (f y) g) := by
  unfold ReflectSL.mark
  split
  · rfl
  · split <;> rfl

variable [Fact p.Prime]

abbrev slots (p : ℕ) [Fact p.Prime] := ReflectWord.slots (ZMod p)

def chooseWord (y : I) (c : Bool) (u : Bits (slots p)) (v : Test I) : List (Ref I p) :=
  if c then emit ((Test.compile p y v).map (ReflectSL.lift p))
  else emit (ReflectWord.test (ReflectSL.mark p y) u)

theorem choose_ok (y : I) (c : Bool) (u : Bits (slots p)) (v : Test I) :
    (chooseWord p y c u v).map (letter f p) = chooseWord p (f y) c u (translate f v) := by
  unfold chooseWord
  split
  · rw [emit_lift,translated_compile]
  · simp only [ReflectWord.test,rel,emit_append,emit_rev,List.map_append,List.map_reverse,emit_mark]

def cap (p n L : ℕ) := 2 * max (Test.bound p n L) (3*1)

theorem choose_length (y : I) (c : Bool) (u : Bits (slots p)) (v : Test I)
    (h : Test.Bounded n L v) : (chooseWord p y c u v).length ≤ cap p n L := by
  unfold chooseWord cap
  split
  · apply (emit_length _).trans
    rw [List.length_map]
    exact Nat.mul_le_mul_left _ ((Test.compile_length p y v h).trans (le_max_left ..))
  · apply (emit_length _).trans
    apply Nat.mul_le_mul_left
    apply le_trans _ (le_max_right ..)
    simp only [ReflectWord.test,rel,List.length_append,rev_length]
    exact (Nat.add_le_add (Nat.add_le_add (ReflectSL.mark_length p y _)
      (ReflectSL.mark_length p y _)) (ReflectSL.mark_length p y _)).trans le_rfl

end LinearTest.Time.Encode
