import LinearTest.WordGame

/-!
# Native reflections along a sequence of parity games, P 3.1

A single length bound suffices for a sequence with varying native alphabets,
fair tape lengths, pins, state dimensions, and output tracial dimensions.
The same native reflections realize the vanishing word and pin errors.
-/
noncomputable section
namespace LinearTest.WordGame
open Parity Matrix Finset Filter
open scoped BigOperators Topology

/-- Native unitary involutions on a nonzero finite-dimensional space. -/
structure Native (I : Type) where
  n : Type
  [finite : Fintype n]
  [decEq : DecidableEq n]
  positive : 0 < Fintype.card n
  Y : I → unitaryGroup n ℂ
  involutive : ∀ i, Y i * Y i = 1

def Native.wordError {I : Type} {t : ℕ} (A : Native I) (w : Bits t → List I) : ℝ :=
  letI := A.finite
  letI := A.decEq
  𝔼 z, HS.dist₂ (Words.word A.Y (w z)) 1 ^ 2

def Native.pinError {I : Type} (A : Native I) (j : Option I) : ℝ :=
  letI := A.finite
  letI := A.decEq
  match j with
  | none => 0
  | some i => HS.dist₂ (A.Y i) Signal.negId ^ 2

private theorem native_of_strategy {I : Type} [Fintype I] {t : ℕ} (L : ℕ)
    (w : Bits t → List I) (j : Option I) (hw : ∀ z, (w z).length ≤ L)
    (S : Game.Strategy (game L w j)) :
    ∃ A : Native I,
      A.wordError w ≤ 128 * ((2 : ℝ) ^ bits L)^2 *
        (28 * Rows.factor 4 * Real.sqrt (1 - Game.score S)) ∧
      A.pinError j ≤ 4 * (28 * Rows.factor 4 * Real.sqrt (1 - Game.score S)) := by
  obtain ⟨n, fn, dn, hn, Y, hi, he, hp⟩ := sound L w j hw S
  refine ⟨@Native.mk _ n fn dn hn Y hi, he, ?_⟩
  cases j with
  | none =>
    rw [Native.pinError, Rows.factor_four]
    positivity
  | some i => exact hp i rfl

private lemma Native.word_nonneg {I : Type} {t : ℕ} (A : Native I) (w : Bits t → List I) :
    0 ≤ A.wordError w := expect_nonneg fun _ _ => sq_nonneg _

private lemma Native.pin_nonneg {I : Type} (A : Native I) (j : Option I) :
    0 ≤ A.pinError j := by cases j with
  | none => exact le_rfl
  | some i => exact sq_nonneg _

/-- The sequential soundness conclusion of P 3.1 with varying input alphabets. -/
theorem sequence {I : ℕ → Type} [∀ i, Fintype (I i)] {t : ℕ → ℕ}
    (L : ℕ) (w : ∀ i, Bits (t i) → List (I i)) (j : ∀ i, Option (I i))
    (hw : ∀ i z, (w i z).length ≤ L)
    (S : ∀ i, Game.Strategy (game L (w i) (j i)))
    (hS : Tendsto (fun i => 1 - Game.score (S i)) atTop (𝓝 0)) :
    ∃ A : ∀ i, Native (I i),
      Tendsto (fun i => (A i).wordError (w i)) atTop (𝓝 0) ∧
      Tendsto (fun i => (A i).pinError (j i)) atTop (𝓝 0) := by
  choose A he hp using fun i => native_of_strategy L (w i) (j i) (hw i) (S i)
  have hs : Tendsto (fun i => 28 * Rows.factor 4 * Real.sqrt (1 - Game.score (S i)))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using hS.sqrt.const_mul (28 * Rows.factor 4)
  refine ⟨A, squeeze_zero (fun i => (A i).word_nonneg (w i)) he ?_,
    squeeze_zero (fun i => (A i).pin_nonneg (j i)) hp ?_⟩
  · simpa only [mul_zero] using hs.const_mul (128 * ((2 : ℝ) ^ bits L)^2)
  · simpa only [mul_zero] using hs.const_mul 4

/-- Failure of a uniform gap produces actual no-instances with native reflections
of vanishing error, even when a game's supremum is never attained. -/
theorem of_no_uniform_gap {X : Type*} {I : X → Type} [∀ x, Fintype (I x)] {t : X → ℕ}
    (L : ℕ) (w : ∀ x, Bits (t x) → List (I x)) (j : ∀ x, Option (I x))
    (yes : X → Prop) (hw : ∀ x z, (w x z).length ≤ L)
    (hg : ¬ ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ x, ¬yes x → Game.value (game L (w x) (j x)) ≤ s) :
    ∃ (x : ℕ → X) (A : ∀ i, Native (I (x i))),
      (∀ i, ¬yes (x i)) ∧
      Tendsto (fun i => (A i).wordError (w (x i))) atTop (𝓝 0) ∧
      Tendsto (fun i => (A i).pinError (j (x i))) atTop (𝓝 0) := by
  classical
  rw [Reduction.uniform_gap_iff (fun x => game L (w x) (j x)) yes, not_not] at hg
  obtain ⟨x, S, hx, hS⟩ := hg
  obtain ⟨A, he, hp⟩ := sequence (I := fun i => I (x i)) (t := fun i => t (x i)) L
    (fun i => w (x i)) (fun i => j (x i)) (fun i => hw (x i)) S hS
  exact ⟨x, A, hx, he, hp⟩

end LinearTest.WordGame
