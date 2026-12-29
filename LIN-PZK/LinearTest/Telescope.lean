import LinearTest.HilbertSchmidt
import LinearTest.Parity
import Mathlib.Tactic.Linarith

/-!
Final rectangular-intertwiner step in Lemma 3.2. Row positions are arbitrary
letters; the same tracial operator can appear in many rows, while the Alice
operator is local to a row. No dimension enters the constants.
-/
noncomputable section
namespace LinearTest.HS
open Matrix Words
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m n I : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Squared errors have the rank of the compressed space in the denominator. -/
def gap (V : Matrix m n ℂ) (A : unitaryGroup m ℂ) (U : unitaryGroup n ℂ) : ℝ :=
  ‖A.val * V - V * U.val‖ / Real.sqrt (Fintype.card n)

theorem gap_nonneg (V : Matrix m n ℂ) (A : unitaryGroup m ℂ) (U : unitaryGroup n ℂ) :
    0 ≤ gap V A U := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem gap_mul (V : Matrix m n ℂ) (A B : unitaryGroup m ℂ) (U W : unitaryGroup n ℂ) :
    gap V (A * B) (U * W) ≤ gap V A U + gap V B W := by
  unfold gap
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have e : (A * B).val * V - V * (U * W).val =
      (A.val * V - V * U.val) * W.val + A.val * (B.val * V - V * W.val) := by
    change A.val * B.val * V - V * (U.val * W.val) = _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [right, left]

/-- A common isometry V converts equal products on Alice's side into a
bound on the normalized distance between Bob's two products. -/
theorem gap_compare {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (A : unitaryGroup m ℂ)
    (U W : unitaryGroup n ℂ) :
    dist₂ U W ≤ gap V A U + gap V A W := by
  unfold dist₂ gap
  rw [← add_div, ← isometry hV (U.val - W.val), Matrix.mul_sub]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [norm_sub_rev (A.val * V) (V * U.val)]
  simpa only [dist_eq_norm] using dist_triangle (V * U.val) (A.val * V) (V * W.val)

variable (V : Matrix m n ℂ) (A : I → unitaryGroup m ℂ) (U : I → unitaryGroup n ℂ)

def sumSq (e : I → ℝ) (w : List I) := (w.map fun i => e i ^ 2).sum

private theorem cross_sum (e : I → ℝ) (u : ℝ) (w : List I) :
    2 * u * (w.map e).sum ≤ w.length * u ^ 2 + sumSq e w := by
  induction w with
  | nil => simp [sumSq]
  | cons i w ih =>
    simp only [sumSq, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith only [ih, sq_nonneg (u - e i)]

theorem list_sq (e : I → ℝ) (w : List I) : (w.map e).sum ^ 2 ≤ w.length * sumSq e w := by
  induction w with
  | nil => simp [sumSq]
  | cons i w ih =>
    have h := cross_sum e (e i) w
    simp only [sumSq, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at h ih ⊢
    linarith only [h, ih]

theorem gap_word (w : List I) :
    gap V (word A w) (word U w) ≤ (w.map fun i => gap V (A i) (U i)).sum := by
  induction w with
  | nil => simp [word, gap]
  | cons i w ih =>
    rw [word, word, List.map_cons, List.sum_cons]
    exact (gap_mul _ _ _ _ _).trans (add_le_add le_rfl ih)

variable {V}

/-- Products can have either sign. For a prescribed sign choose T the
corresponding scalar matrix on the small space. -/
theorem row_product (hV : Vᴴ * V = 1) (w : List I) (T : unitaryGroup n ℂ)
    (h : (word A w).val * V = V * T.val) :
    dist₂ (word U w) T ^ 2 ≤ w.length * sumSq (fun i => gap V (A i) (U i)) w := by
  have he : gap V (word A w) T = 0 := by simp [gap, h]
  have hd := gap_compare hV (word A w) (word U w) T
  rw [he, add_zero] at hd
  exact (pow_le_pow_left₀ (invariant.nonneg _ _) (hd.trans (gap_word V A U w)) 2).trans
    (list_sq _ _)

/-- Squared within-row commutation error. -/
theorem row_commute (hV : Vᴴ * V = 1) (i j : I) (hc : A i * A j = A j * A i) :
    dist₂ (U i * U j) (U j * U i) ^ 2 ≤
      8 * (gap V (A i) (U i) ^ 2 + gap V (A j) (U j) ^ 2) := by
  have hd := gap_compare hV (A i * A j) (U i * U j) (U j * U i)
  have h₁ := gap_mul V (A i) (A j) (U i) (U j)
  have h₂ := gap_mul V (A j) (A i) (U j) (U i)
  rw [← hc] at h₂
  have h : dist₂ (U i * U j) (U j * U i) ≤ 2 * (gap V (A i) (U i) + gap V (A j) (U j)) := by
    linarith only [hd, h₁, h₂]
  apply (pow_le_pow_left₀ (invariant.nonneg _ _) h 2).trans
  linarith only [sq_nonneg (gap V (A i) (U i) - gap V (A j) (U j))]

open Parity

/-- Specialization of the fully expanded parity-row bound to the actual
normalized Hilbert–Schmidt distance, with a shared singleton zero pin. -/
theorem tracial_bound (S : Global I (unitaryGroup n ℂ))
    (B : Local (unitaryGroup n ℂ)) (w : List I) (o : unitaryGroup n ℂ)
    (hp : B.p.v 0 = S.P) (hp' : B.p.v w.length = S.P)
    (hq : B.q.v 0 = S.Q) (hq' : B.q.v w.length = S.Q) :
    let l := rows S B w
    let k : ℝ := l.length
    dist₂ (word (fun i => (S.Y i).x) w) 1 ^ 2 ≤
      32 * (k * (l.map fun r => padded dist₂ o r ^ 2).sum + k ^ 2 * dist₂ o 1 ^ 2) :=
  squared_bound S B invariant w o hp hp' hq hq'

end LinearTest.HS
