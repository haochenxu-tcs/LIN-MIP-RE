import LinearTest.ReflectSequence
import LinearTest.MarkerSL
import LinearTest.AtomFamily

/-!
# A parity game with one designated phase generator (P §§2–3)

A native signed word always uses the left alphabet. The copy of SL₂
uses the same left name for its upper transvection and the distinguished
pin for its central element. Every other matrix uses a fresh name.
-/
noncomputable section
namespace LinearTest.ReflectSL
open Parity Words Matrix Finset Filter
open scoped BigOperators MatrixGroups Topology Classical

variable {I : Type} {t : ℕ} {G : Type} [Group G]

abbrev orient (Y : I → G) (z : I × Bool) := Atom.orient Y z
abbrev Index (I : Type) (p : ℕ) := I ⊕ SL(2,ZMod p)
abbrev Native (I : Type) (p : ℕ) := ReflectWord.Native (Index I p)

variable (p : ℕ)

def lift (z : I × Bool) : ReflectWord.Lit (Index I p) :=
  if z.2 then .pos (.inl z.1) else .neg (.inl z.1)

def rels (w : Bits t → List (I × Bool)) (z : Bits t) := (w z).map (lift p)

theorem rels_length {L : ℕ} (w : Bits t → List (I × Bool)) (hlen : ∀ z, (w z).length ≤ L) :
    ∀ z, (rels p w z).length ≤ L := by simpa only [rels,List.length_map] using hlen

theorem rels_eval (j : G) (g : Index I p → G) (v : List (I × Bool)) :
    word (ReflectWord.eval j g) (v.map (lift p)) = word (orient (fun i => g (.inl i))) v := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    rw [List.map_cons, word, ih, word]
    rcases z with ⟨i,_|_⟩ <;> rfl

def mark (y : I) (x : SL(2,ZMod p)) : List (ReflectWord.Lit (Index I p)) :=
  if x = Signal.center (ZMod p) then [.pin]
  else if x = Signal.upper (ZMod p) then [.pos (.inl y)]
  else [.pos (.inr x)]

theorem mark_length (y : I) (x : SL(2,ZMod p)) : (mark p y x).length ≤ 1 := by
  unfold mark
  split
  · exact le_rfl
  · split <;> exact le_rfl

theorem mark_center (y : I) : mark p y (Signal.center (ZMod p)) = [.pin] := by simp [mark]

variable [Fact p.Prime]

theorem mark_upper (y : I) : mark p y (Signal.upper (ZMod p)) = [.pos (.inl y)] := by
  have h : Signal.upper (ZMod p) ≠ Signal.center (ZMod p) := by
    intro he
    exact one_ne_zero (α := ZMod p) (congrArg (fun x : SL(2,ZMod p) => x.val 0 1) he)
  simp [mark,h]

omit [Fact p.Prime] in
theorem mark_eval (j : G) (g : I → G) (y : I) (v : SL(2,ZMod p) →* G)
    (hc : v (Signal.center (ZMod p)) = j) (hu : g y = v (Signal.upper (ZMod p)))
    (x : SL(2,ZMod p)) :
    word (ReflectWord.eval j (Sum.elim g v)) (mark p y x) = v x := by
  by_cases hx : x = Signal.center (ZMod p)
  · rw [hx, mark_center, word, word, mul_one, hc]; rfl
  by_cases hy : x = Signal.upper (ZMod p)
  · rw [mark,if_neg hx,if_pos hy,word,word,mul_one,hy]
    exact hu
  rw [mark,if_neg hx,if_neg hy,word,word,mul_one]
  rfl

section Game
variable (L : ℕ) [Fintype I] (w : Bits t → List (I × Bool)) (y : I)

def game := ReflectWord.game (max L (3*1)) (ReflectWord.mix (rels p w) (mark p y))

theorem arity : Game.ArityFour (game p L w y) := ReflectWord.arity _ _

theorem attained [Finite G] (hlen : ∀ z, (w z).length ≤ L) (hp : (2 : ZMod p) ≠ 0)
    (g : I → G) (hy : orderOf (g y) = p) (hw : ∀ z, word (orient g) (w z) = 1) :
    Game.attained (game p L w y) := by
  letI := Fintype.ofFinite G
  obtain ⟨P,u,v,hF,_,_,_,_,hu,hneg,_⟩ := MarkerSL.glue hp (g y) hy hp
  have hc : v (Signal.center (ZMod p)) = P.marker :=
    P.signed_injective hp (LinearEquiv.ext fun x => (hneg x).trans (P.negative x).symm)
  have hn : P.marker ≠ 1 := by
    intro h
    exact P.free 1 (Equiv.congr_fun (congrArg Subtype.val h) 1)
  refine ReflectWord.mixed_attained (rels p w) (mark p y) (rels_length p w hlen)
    (mark_length p y) P.marker hn (Subtype.ext (Equiv.ext P.invol))
    (fun s => Subtype.ext (Equiv.ext (P.commute_j s))) (Sum.elim (fun i => u (g i)) v) ?_ ?_
  · intro z
    rw [rels, rels_eval]
    have h : orient (fun i => u (g i)) = (fun z => u (orient g z)) := by
      funext z
      rcases z with ⟨i,_|_⟩
      · exact (map_inv u (g i)).symm
      · rfl
    change word (orient (fun i => u (g i))) (w z) = _
    rw [h, word_map, hw, map_one]
  · intro x z
    simp only [mark_eval p P.marker (fun i => u (g i)) y v hc hu, map_mul]

end Game

section Extraction
variable {p : ℕ} (A : Native I p)

def unitary (i : I) : A.Mat :=
  letI := A.finite
  letI := A.decEq
  ReflectWord.read A.Y (.inl i)

def error (w : Bits t → List (I × Bool)) : ℝ :=
  letI := A.finite
  letI := A.decEq
  𝔼 z, HS.dist₂ (word (orient (unitary A)) (w z)) 1 ^ 2

def phaseError (y : I) (D : A.Mat) : ℝ :=
  letI := A.finite
  letI := A.decEq
  HS.dist₂ (unitary A y) D

theorem error_eq (w : Bits t → List (I × Bool)) :
    ReflectWord.error A (rels p w) = error A w := by
  letI := A.finite
  letI := A.decEq
  simp only [ReflectWord.error, ReflectWord.value, rels, rels_eval]
  rfl

theorem phase_eq [Fact p.Prime] (y : I) (D : A.Mat) :
    ReflectWord.phaseError A (mark p y) D = phaseError A y D := by
  letI := A.finite
  letI := A.decEq
  simp only [ReflectWord.phaseError, ReflectWord.value, mark_upper, word, mul_one]
  rfl

end Extraction

theorem sequence {I : ℕ → Type} [∀ m, Fintype (I m)] {t : ℕ → ℕ}
    (L : ℕ) (w : ∀ m, Bits (t m) → List (I m × Bool)) (y : ∀ m, I m)
    (hlen : ∀ m z, (w m z).length ≤ L)
    (S : ∀ m, Game.Strategy (game p L (w m) (y m)))
    (hS : Tendsto (fun m => 1 - Game.score (S m)) atTop (𝓝 0)) :
    ∃ A : ∀ m, Native (I m) p,
      Tendsto (fun m => error (A m) (w m)) atTop (𝓝 0) ∧
      Tendsto (fun m => (A m).pinError (some none)) atTop (𝓝 0) ∧
      ∀ D : ∀ m, (A m).Mat,
        Tendsto (fun m => phaseError (A m) (y m) (D m)) atTop (𝓝 0) →
        ∀ b : ℝ, b < 1 / 36 → ∀ᶠ m in atTop, b < (A m).mass (D m) := by
  obtain ⟨A,hA,hp,hD⟩ := ReflectWord.marker_sequence (I := fun m => Index (I m) p)
    (t := t) L 1 (fun m => rels p (w m)) (fun m => mark p (y m))
    (fun m => rels_length p _ (hlen m)) (fun m => mark_length p (y m))
    (fun m => mark_center p (y m)) S hS
  refine ⟨A, ?_, hp, fun D h => hD D ?_⟩
  · simpa only [error_eq] using hA
  · simpa only [phase_eq] using h

end LinearTest.ReflectSL
