import LinearTest.FiniteRepresentation
import LinearTest.WordComplete
import LinearTest.WordMarker
import Mathlib.Data.Fintype.Option

/-!
# Oriented native words in a finite group with a marked central involution

P §§2.2–3. Ordinary unitary generators may have arbitrary orders.
Both orientations use the same two reflection names in opposite orders.
The negative pin occupies a separate name and remains a singleton.
-/

noncomputable section
namespace LinearTest.ReflectWord
open Parity Words Finset Matrix
open scoped BigOperators

inductive Lit (I : Type)
  | pin
  | pos (i : I)
  | neg (i : I)
  deriving DecidableEq

abbrev Letter (I : Type) := Option (I × Bool)

variable {I G F : Type} [Group G] [Group F]

def eval (j : G) (g : I → G) : Lit I → G
  | .pin => j
  | .pos i => g i
  | .neg i => (g i)⁻¹

def expand : Lit I → List (Letter I)
  | .pin => [none]
  | .pos i => [some (i,true),some (i,false)]
  | .neg i => [some (i,false),some (i,true)]

def emit (w : List (Lit I)) := w.flatMap expand

theorem emit_append (w v : List (Lit I)) : emit (w ++ v) = emit w ++ emit v :=
  List.flatMap_append

theorem emit_length (w : List (Lit I)) : (emit w).length ≤ 2 * w.length := by
  induction w with
  | nil => simp [emit]
  | cons x s ih =>
    change (expand x ++ emit s).length ≤ _
    rw [List.length_append, List.length_cons]
    have hx : (expand x).length ≤ 2 := by cases x <;> simp [expand]
    omega

def Lit.rev : Lit I → Lit I
  | .pin => .pin
  | .pos i => .neg i
  | .neg i => .pos i

def rev (w : List (Lit I)) : List (Lit I) := w.reverse.map Lit.rev

theorem rev_length (w : List (Lit I)) : (rev w).length = w.length := by simp [rev]

theorem emit_rev (w : List (Lit I)) : emit (rev w) = (emit w).reverse := by
  induction w with
  | nil => rfl
  | cons x s ih =>
    rw [show rev (x :: s) = rev s ++ [x.rev] by simp [rev], emit_append, ih]
    change _ = (expand x ++ emit s).reverse
    rw [List.reverse_append]
    cases x <;> rfl

theorem eval_rev (j : G) (hj : j * j = 1) (g : I → G) (w : List (Lit I)) :
    word (eval j g) (rev w) = (word (eval j g) w)⁻¹ := by
  induction w with
  | nil => simp [word, rev]
  | cons x s ih =>
    rw [show rev (x :: s) = rev s ++ [x.rev] by simp [rev], MarkerWord.append, ih,
      word, word, mul_one, word, _root_.mul_inv_rev]
    cases x <;> simp [Lit.rev, eval, inv_eq_of_mul_eq_one_right hj]

def read (Y : Letter I → G) (i : I) := Y (some (i,true)) * Y (some (i,false))

theorem evaluate (Y : Letter I → G) (hY : ∀ x, Y x * Y x = 1) (w : List (Lit I)) :
    word Y (emit w) = word (eval (Y none) (read Y)) w := by
  induction w with
  | nil => rfl
  | cons x s ih =>
    change word Y (expand x ++ emit s) = _
    rw [MarkerWord.append, ih, word]
    cases x <;> simp [expand, eval, word, read, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (hY _)]

theorem realize (j : G) (hj : j * j = 1) (g : I → G) (ρ : G →* F)
    (hf : ∀ x, ∃ a b : F, a * a = 1 ∧ b * b = 1 ∧ a * b = ρ x) :
    ∃ Y : Letter I → F, (∀ x, Y x * Y x = 1) ∧ Y none = ρ j ∧
      ∀ w, word Y (emit w) = ρ (word (eval j g) w) := by
  choose a b ha hb hab using hf
  let Y : Letter I → F := fun k => match k with
    | none => ρ j
    | some (i,true) => a (g i)
    | some (i,false) => b (g i)
  have hY : ∀ x, Y x * Y x = 1 := by
    rintro (_ | ⟨i,_|_⟩)
    · change ρ j * ρ j = 1
      rw [← map_mul, hj, map_one]
    · exact hb _
    · exact ha _
  refine ⟨Y,hY,rfl,fun w => ?_⟩
  have he : eval (Y none) (read Y) = (fun i => ρ (eval j g i)) := by
    funext i
    cases i with
    | pin => rfl
    | pos i => exact hab _
    | neg i => change (a _ * b _)⁻¹ = ρ (_⁻¹); rw [hab,map_inv]
  rw [evaluate Y hY, he, word_map]

variable [Fintype I] {t : ℕ} (L : ℕ) (w : Bits t → List (Lit I))

def game := WordGame.game (2 * L) (fun z => emit (w z)) (some none)

theorem arity : Game.ArityFour (game L w) := WordGame.arity _ _ _

variable (hw : ∀ z, (w z).length ≤ L)
include hw

theorem attained [Finite G] (j : G) (hne : j ≠ 1) (hj : j * j = 1) (hc : ∀ x, x * j = j * x)
    (g : I → G) (h : ∀ z, word (eval j g) (w z) = 1) :
    Game.attained (game L w) := by
  obtain ⟨F,hF,fin,ρ,d,hd,π,hpin,hf⟩ := ReflectGroup.represent j hne hj hc
  obtain ⟨Y,hY,hy,he⟩ := realize j hj g ρ hf
  refine WordGame.of_representation (2 * L) (fun z => emit (w z)) (some none)
    (fun z => (emit_length _).trans (Nat.mul_le_mul_left _ (hw z))) π hd Y hY ?_ ?_
  · intro z
    rw [he,h,map_one]
  · rintro x h
    cases h
    exact (congrArg π hy).trans hpin

theorem sound (S : Game.Strategy (game L w)) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), 0 < Fintype.card n ∧
      ∃ (j : unitaryGroup n ℂ) (g : I → unitaryGroup n ℂ), j * j = 1 ∧
        (𝔼 z, HS.dist₂ (word (eval j g) (w z)) 1 ^ 2) ≤
          128 * ((2:ℝ) ^ WordGame.bits (2 * L))^2 *
          (28 * Rows.factor 4 * Real.sqrt (1 - Game.score S)) ∧
        HS.dist₂ j Signal.negId ^ 2 ≤ 4 * (28 * Rows.factor 4 * Real.sqrt (1 - Game.score S)) := by
  obtain ⟨n,fn,dn,hn,Y,hY,he,hp⟩ := WordGame.sound (2 * L) (fun z => emit (w z)) (some none)
    (fun z => (emit_length _).trans (Nat.mul_le_mul_left _ (hw z))) S
  refine ⟨n,fn,dn,hn,Y none,read Y,hY none,?_,hp none rfl⟩
  simpa only [evaluate Y hY] using he

end LinearTest.ReflectWord
