import LinearTest.Sequential
import LinearTest.Sampling
import LinearTest.RowGame

/-!
# The row-to-word error budget for the parity sampler in P 3.1

The shared zero variable and the optional negative pin are read from exactly
the same reflection tuple as all padded triples. A slot outside the list pays
only the residual of the positive pin. Averaging is with respect to actual
fair tape draws, retaining all repetitions of rows and variables.
-/
noncomputable section
namespace LinearTest.RowBounds
open Matrix Finset Parity HS
open scoped BigOperators

def mapTriple {V G : Type} (R : V → G) (r : Triple V) : Triple G :=
  (R r.1, R r.2.1, R r.2.2)

section Product
variable {n : Type} [Fintype n] [DecidableEq n] {e : ℝ}

private lemma four {U : Fin 4 → unitaryGroup n ℂ} (h : Rows.Residual U false e) :
    dist₂ (U 0 * U 1 * U 2 * U 3) 1 ^ 2 ≤ e := by
  have hp := h.1
  rw [show List.ofFn (id : Fin 4 → Fin 4) = [0, 1, 2, 3] by decide] at hp
  simpa only [Words.word, mul_one, mul_assoc, Rows.target, Bool.false_eq_true, if_false] using hp

private lemma single {U : Fin 1 → unitaryGroup n ℂ} {b : Bool} (h : Rows.Residual U b e) :
    dist₂ (U 0) (Rows.target b) ^ 2 ≤ e := by
  have hp := h.1
  rw [show List.ofFn (id : Fin 1 → Fin 1) = [0] by decide] at hp
  simpa only [Words.word, mul_one] using hp

end Product

private lemma combine {p q f g r : ℝ} (hp : p ≤ f) (hq : q ≤ g) (hr : 0 ≤ r) :
    1 / 2 * p + 1 / 4 * q ≤ f / 2 + g / 4 + r / 4 := by linarith

private lemma pin_bound {f g r x : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : x ≤ r) :
    x ≤ 4 * (f / 2 + g / 4 + r / 4) := by linarith

open RowGame

/-- The half-weight list branch and the quarter-weight explicit zero pin
are charged jointly. The remaining quarter-weight branch controls the marker
if it is present. Otherwise this last branch samples the zero pin too. -/
theorem bounds {V : Type} [Fintype V] {t : ℕ} (b : ℕ)
    (l : Bits t → List (Triple V)) (j : Option V) (good : RowGame.Good l)
    (T : Sequential.Tuple (RowGame.game b l j good)) :
    letI := T.finite
    letI := T.decEq
    ∃ (R : V → unitaryGroup T.n ℂ) (o : unitaryGroup T.n ℂ),
      (∀ v, R v * R v = 1) ∧ o * o = 1 ∧
      (1 / 2 * (𝔼 z, 𝔼 i, Parity.sample (l z)
        (fun r => padded dist₂ o (mapTriple R r) ^ 2) (dist₂ o 1 ^ 2) (slot b i).val) +
        1 / 4 * dist₂ o 1 ^ 2 ≤ (𝔼 w, T.e ((game b l j good).draw w))) ∧
      ∀ y, j = some y → dist₂ (R y) Signal.negId ^ 2 ≤
        4 * (𝔼 w, T.e ((game b l j good).draw w)) := by
  letI := T.finite
  letI := T.decEq
  let R : V → unitaryGroup T.n ℂ := fun v => T.U (idx V (some v))
  let o : unitaryGroup T.n ℂ := T.U (idx V none)
  let P : ℝ → (n : ℕ) → (Fin n → Fin (Fintype.card (Option V))) → Bool → Prop :=
    fun e _ u s => Rows.Residual (fun i => T.U (u i)) s e
  have hz : dist₂ o 1 ^ 2 ≤ T.e (zero l) :=
    single (U := fun _ => o) (b := false) ((zero_iff b l j good (P (T.e (zero l)))).mp (T.residual (zero l)))
  have hrow (z : Bits t) (i : Fin (l z).length) :
      padded dist₂ o (mapTriple R ((l z).get i)) ^ 2 ≤ T.e (atRow l z i) :=
    four (U := fun i' => T.U (RowGame.ports ((l z).get i) i'))
      ((atRow_iff b l j good z i (P (T.e (atRow l z i)))).mp (T.residual (atRow l z i)))
  have hpick (z : Bits t) (a : Bits b) :
      Parity.sample (l z) (fun r => padded dist₂ o (mapTriple R r) ^ 2)
        (dist₂ o 1 ^ 2) (slot b a).val ≤ T.e (pick l z (slot b a).val) := by
    unfold Parity.sample pick
    split
    · rename_i hi
      exact hrow z ⟨_, hi⟩
    · exact hz
  refine ⟨R, o, fun v => T.involutive (idx V (some v)), T.involutive (idx V none), ?_, ?_⟩
  · rw [law b l j good T.e]
    exact combine (expect_le_expect fun z _ => expect_le_expect fun a _ => hpick z a)
      hz (T.nonneg _)
  · intro y hy
    rw [law b l j good T.e]
    refine pin_bound (expect_nonneg fun z _ => expect_nonneg fun a _ =>
      T.nonneg (pick l z (slot b a).val)) (T.nonneg (zero l)) ?_
    have hh : dist₂ (T.U (idx V j)) (Rows.target j.isSome) ^ 2 ≤ T.e (pin l j) :=
      single (U := fun _ => T.U (idx V j)) (b := j.isSome)
        ((pin_iff b l j good (P (T.e (pin l j)))).mp (T.residual (pin l j)))
    rw [show idx V j = idx V (some y) from congrArg (idx V) hy,
      show j.isSome = true by rw [hy]; rfl] at hh
    exact hh

/-- Obtain a common finite tuple directly from any mixed-state POVM strategy. -/
theorem tuple_of_strategy {V : Type} [Fintype V] {t : ℕ} (b : ℕ)
    (l : Bits t → List (Triple V)) (j : Option V) (good : RowGame.Good l)
    (S : Game.Strategy (game b l j good)) :
    ∃ T : Sequential.Tuple (game b l j good),
      (𝔼 w, T.e ((game b l j good).draw w)) ≤ 28 * Rows.factor 4 * Real.sqrt (1 - Game.score S) := by
  obtain ⟨n, fn, dn, hn, U, e, hu, he, hb⟩ := Rows.lemma_3_2 S
  exact ⟨@Sequential.Tuple.mk _ n fn dn hn U e hu he, hb⟩

end LinearTest.RowBounds
