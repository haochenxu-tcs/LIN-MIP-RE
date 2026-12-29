import LinearTest.Game
import LinearTest.Disagreement
import LinearTest.Signal

/-!
# Aggregating the Schmidt rounding for the actual incidence distribution

Each row has its own commuting Alice observables and legal parity. With
its given input under a pure diagonal state, this module produces the
conclusion of Lemma 3.2 with explicit constants for arbitrary positive finite row widths.
-/
noncomputable section
namespace LinearTest.Rows
open Game Matrix Finset HS Words
open scoped BigOperators Matrix

abbrev Tape (G : LCS) := Fin G.tape → Bool
abbrev Inc (G : LCS) := Σ t : Tape G, Fin (G.arity (G.draw t))

def μ (G : LCS) (p : Inc G) : ℝ :=
  (1 / (G.arity (G.draw p.1) : ℝ)) / Fintype.card (Tape G)

theorem incidence (G : LCS) (f : Inc G → ℝ) :
    ∑ p, μ G p * f p = 𝔼 t, 𝔼 i, f ⟨t,i⟩ := by
  rw [Fintype.sum_sigma, Fintype.expect_eq_sum_div_card, Finset.sum_div]
  apply sum_congr rfl
  intro t _
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_div, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  unfold μ
  dsimp only
  ring

theorem total (G : LCS) : ∑ p, μ G p = 1 := by
  have h (t : Tape G) : (𝔼 _i : Fin (G.arity (G.draw t)), (1 : ℝ)) = 1 := by
    haveI : NeZero (G.arity (G.draw t)) := ⟨(G.positive _).ne'⟩
    exact Fintype.expect_const _
  simpa only [mul_one, h, Fintype.expect_const] using incidence G (fun _ => 1)

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def target (b : Bool) : unitaryGroup n ℂ := if b then Signal.negId else 1

theorem word_product {k : ℕ} (A : Fin k → unitaryGroup m ℂ) :
    (word A (List.ofFn id)).val = Measurement.product (fun i => (A i).val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm {I J : Type} (f : J → unitaryGroup m ℂ) (g : I → J) (l : List I) :
        word f (l.map g) = word (fun i => f (g i)) l := by
      induction l with
      | nil => rfl
      | cons _ _ h => rw [List.map_cons, word, word, h]
    rw [List.ofFn_succ, word, Measurement.product]
    have he : List.ofFn (fun i : Fin k => id i.succ) =
        (List.ofFn (id : Fin k → Fin k)).map Fin.succ := by rw [List.map_ofFn]; rfl
    rw [he, hm]
    exact congrArg (fun B => (A 0).val * B) (ih (fun i => A i.succ))

def factor (K : ℕ) : ℝ := max 16 (K : ℝ) * K

theorem factor_four : factor 4 = 64 := by norm_num [factor]

section Local

variable {V : Matrix m n ℂ} {k : ℕ} (A : Fin k → unitaryGroup m ℂ) (U : Fin k → unitaryGroup n ℂ)

/-- Both error estimates use one per-row budget, regardless of query. -/
def budget (V : Matrix m n ℂ) (K : ℕ) : ℝ := factor K * 𝔼 i, gap V (A i) (U i) ^ 2

def Residual (U : Fin k → unitaryGroup n ℂ) (b : Bool) (e : ℝ) : Prop :=
  dist₂ (word U (List.ofFn id)) (target b) ^ 2 ≤ e ∧
  ∀ i j, dist₂ (U i * U j) (U j * U i) ^ 2 ≤ e

theorem row_bound (hV : Vᴴ * V = 1) (b : Bool) {K : ℕ} (hk : k ≤ K)
    (hc : ∀ i j, A i * A j = A j * A i)
    (hs : Measurement.product (fun i => (A i).val) = Measurement.signed b 1) :
    Residual U b (budget A U V K) := by
  have hprod : (word A (List.ofFn id)).val * V = V * (target b).val := by
    rw [word_product, hs]
    cases b
    · change 1 * V = V * 1
      rw [Matrix.one_mul, Matrix.mul_one]
    · change (-1 : Matrix m m ℂ) * V = V * (-1 : Matrix n n ℂ)
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one]
  let f := fun i => gap V (A i) (U i) ^ 2
  have hn (i : Fin k) : 0 ≤ f i := sq_nonneg _
  have he : ∑ i, f i = k * (𝔼 i, f i) := by
    simpa using (Fintype.card_mul_expect f).symm
  have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk
  have hu : (∑ i, f i) ≤ K * (𝔼 i, f i) :=
    he.le.trans (mul_le_mul_of_nonneg_right hk' (expect_nonneg fun i _ => hn i))
  have hv : max 16 (K : ℝ) * (∑ i, f i) ≤ budget A U V K := by
    unfold budget factor
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hn' : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => hn i
  constructor
  · have h := row_product A U hV (List.ofFn id) (target b) hprod
    rw [List.length_ofFn, sumSq, List.map_ofFn, List.sum_ofFn] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (hk'.trans (le_max_right _ _))
      (show 0 ≤ ∑ i, f i from sum_nonneg fun i _ => hn i)).trans hv)
  · intro i j
    have h (a : Fin k) : f a ≤ ∑ i, f i := single_le_sum (fun i _ => hn i) (mem_univ a)
    apply (row_commute A U hV i j (hc i j)).trans
    change 8 * (f i + f j) ≤ _
    have h₁ := (mul_le_mul_of_nonneg_right (le_max_left 16 (K : ℝ)) hn').trans hv
    linarith only [h i, h j, h₁]

end Local

def read (G : LCS) (p : Inc G) := G.port (G.draw p.1) p.2

/-- The output is one common tracial tuple with an error function
controlling every product and every pair in its row. Sampling a row
twice via different tapes causes no change in its shared observables. -/
theorem rounded_rows (G : LCS) {d : m → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hn : ∑ i, (d i)^2 = 1)
    (A : ∀ r : Fin G.rows, Fin (G.arity r) → unitaryGroup m ℂ)
    (Y : Fin G.vars → unitaryGroup m ℂ)
    (ha : ∀ r i, A r i * A r i = 1) (hy : ∀ j, Y j * Y j = 1)
    (hc : ∀ r i j, A r i * A r j = A r j * A r i)
    (hs : ∀ r, Measurement.product (fun i => (A r i).val) = Measurement.signed (G.rhs r) 1)
    {ε : ℝ}
    (hε : (𝔼 t, 𝔼 i, Disagreement.loss (diagonal (fun i => (d i : ℂ)))
      (A (G.draw t) i).val (Y (G.port (G.draw t) i)).val) ≤ ε) :
    ∃ s : ℝ, 0 < Fintype.card {i // s ≤ (d i)^2} ∧
      ∃ (U : Fin G.vars → unitaryGroup {i // s ≤ (d i)^2} ℂ) (e : Fin G.rows → ℝ),
        (∀ j, U j * U j = 1) ∧
        (∀ r, Residual (fun i => U (G.port r i)) (G.rhs r) (e r)) ∧
        (𝔼 t, e (G.draw t)) ≤ factor G.maxArity * (16 * ε + 8 * Real.sqrt (2 * ε)) := by
  let X : Inc G → unitaryGroup m ℂ := fun p => A (G.draw p.1) p.2
  have hp : ∀ p, 0 ≤ μ G p := by intro p; unfold μ; positivity
  obtain ⟨s, _, _, hpos, U, hU, hV, hu⟩ :=
    Disagreement.rounded_gap (read G) hd hn (A := X) (Y := Y)
      (fun p => ha _ _) hy hp (total G) (ε := ε) (by rw [incidence]; exact hε)
  let V := Rounding.incl (fun i => s ≤ (d i)^2)
  refine ⟨s, hpos, U, fun r => budget (A r) (fun i => U (G.port r i)) V G.maxArity, hU,
    fun r => row_bound _ _ hV _ (G.width r) (hc r) (hs r), ?_⟩
  rw [incidence] at hu
  simp only [budget, ← mul_expect]
  exact mul_le_mul_of_nonneg_left hu (by unfold factor; positivity)

end LinearTest.Rows
