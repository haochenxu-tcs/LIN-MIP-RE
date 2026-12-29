import LinearTest.ReadNames
import LinearTest.FillNames
import LinearTest.RowBounds
import LinearTest.RowPerfect
import Mathlib.Data.Nat.Log

/-!
# An actual parity game for a sampled word system (P 3.1)

The tape indexed by t bits chooses the native word. The independently
generated slots use a number of bits depending only on the length bound L.
Both conclusions use exactly the same compiled LCS and shared names.
-/
noncomputable section
namespace LinearTest.WordGame
open Parity Names Finset Matrix
open scoped BigOperators

def bits (L : ℕ) := Nat.log 2 (L * (L + 249)) + 1

theorem fits (L : ℕ) : L * (L + 249) ≤ 2 * 2^bits L := by
  have h : L * (L + 249) < 2 ^ bits L := Nat.lt_pow_succ_log_self (by decide) _
  omega

variable {I : Type} [Fintype I] {t : ℕ} (L : ℕ) (w : Bits t → List I) (j : Option I)

def lists (z : Bits t) := emit L z (w z)
def pin (L t : ℕ) (j : Option I) : Option (Var I (Bits t) L) := j.map fun i => .x (.Y i)

omit [Fintype I] in
theorem good : RowGame.Good (lists L w) := fun z => emit_distinct L z (w z)

def game : Game.LCS := RowGame.game (bits L) (lists L w) (pin L t j) (good L w)

theorem arity : Game.ArityFour (game L w j) := RowGame.arity_four _ _ _ _

theorem shape (r : Fin (game L w j).rows) :
    (game L w j).arity r = 1 ∨ (game L w j).arity r = 4 := RowGame.shape _ _ _ _ r

variable (hw : ∀ z, (w z).length ≤ L)
include hw

theorem attained {n : Type} [Fintype n] [DecidableEq n] (hn : 0 < Fintype.card n)
    (A : Global I (unitaryGroup n ℂ))
    (ha : ∀ z, ∃ B : Local (unitaryGroup n ℂ), B.p.v 0 = A.P ∧ B.p.v (w z).length = A.P ∧
      B.q.v 0 = A.Q ∧ B.q.v (w z).length = A.Q ∧ Satisfied (rows A B (w z)))
    (hj : ∀ i, j = some i → (A.Y i).x.val = -1) : Game.attained (game L w j) := by
  obtain ⟨R,hi,he,hs⟩ := fill L w hw A ha
  apply RowGame.attained_of_rows _ _ _ _ hn R hi
  · intro z r hr
    exact hs z (toTriple R r) (List.mem_map_of_mem hr)
  · intro y hy
    obtain ⟨i,heq,rfl⟩ := Option.map_eq_some_iff.mp hy
    rw [he]
    exact hj i heq

/-- Uniform error estimates for arbitrary finite tensor strategies.
The two dimensions and the state are implicit in S, with no synchrony
or projectivity hypothesis. -/
theorem sound (S : Game.Strategy (game L w j)) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), 0 < Fintype.card n ∧
    ∃ Y : I → unitaryGroup n ℂ, (∀ i, Y i * Y i = 1) ∧
      (𝔼 z, HS.dist₂ (Words.word Y (w z)) 1 ^ 2) ≤
        128 * ((2 : ℝ) ^ bits L)^2 * (28 * Rows.factor 4 * Real.sqrt (1 - Game.score S)) ∧
      ∀ i, j = some i → HS.dist₂ (Y i) Signal.negId ^ 2 ≤
        4 * (28 * Rows.factor 4 * Real.sqrt (1 - Game.score S)) := by
  obtain ⟨T,hT⟩ := RowBounds.tuple_of_strategy (bits L) (lists L w) (pin L t j) (good L w) S
  letI := T.finite
  letI := T.decEq
  obtain ⟨R,o,hR,_,he,hj⟩ := RowBounds.bounds (bits L) (lists L w) (pin L t j) (good L w) T
  refine ⟨T.n,T.finite,T.decEq,T.positive,fun i => R (.x (.Y i)),fun _ => hR _, ?_,?_⟩
  · have hmain := native_bound R hR HS.invariant w hw (fits L) o
    apply hmain.trans
    generalize ha : (𝔼 z, 𝔼 i, sample (emit L z (w z))
      (fun r => padded HS.dist₂ o (toTriple R r) ^ 2) (HS.dist₂ o 1 ^ 2)
        (slot (bits L) i).val) = a
    have hp : 0 ≤ a := by
      rw [← ha]
      refine expect_nonneg fun z _ => expect_nonneg fun i _ => ?_
      unfold sample
      split <;> exact sq_nonneg _
    have hc : 1/2 * a + 1/4 * HS.dist₂ o 1 ^ 2 ≤
        28 * Rows.factor 4 * Real.sqrt (1 - Game.score S) := by rw [← ha]; exact he.trans hT
    rw [show (128:ℝ) = 64 * 2 by norm_num, mul_right_comm (64:ℝ) 2, mul_assoc (64 * ((2:ℝ)^bits L)^2) 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hc,hp]
  · intro i hi
    exact (hj _ (by simp [pin,hi])).trans (mul_le_mul_of_nonneg_left hT (by norm_num))

end LinearTest.WordGame
