import LinearTest.Game
import LinearTest.Slack

/-!
# Strict Gram feasibility for the upper bound in P §6

The factors are unconstrained complex square matrices. The state need only have
positive trace and the measurements have strictly positive slack. The threshold
test uses the unnormalized score. We prove equivalence for arbitrary real
thresholds and continuity in every entry, at each pair of positive dimensions.
-/
noncomputable section
namespace LinearTest.GramGame
open Matrix Finset Game Filter
open scoped Matrix Kronecker ComplexOrder BigOperators Topology

structure Factors (G : LCS) (d e : ℕ) where
  state : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ
  alice : (r : Fin G.rows) → Game.Answer G r → Matrix (Fin d) (Fin d) ℂ
  bob : Fin G.vars → Bool → Matrix (Fin e) (Fin e) ℂ

variable {G : Game.LCS} {d e : ℕ}

def gram {D : Type} [Fintype D] (A : Matrix D D ℂ) := Aᴴ * A

def tr (F : Factors G d e) : ℝ := (gram F.state).trace.re

def score (F : Factors G d e) : ℝ :=
  𝔼 t, 𝔼 i : Fin (G.arity (G.draw t)),
    ∑ a : Answer G (G.draw t), ∑ b : Bool,
      if accepts (G := G) (G.draw t) i a b then
        (gram F.state * (gram (F.alice (G.draw t) a) ⊗ₖ
          gram (F.bob (G.port (G.draw t) i) b))).trace.re
      else 0

def Pass (q : ℝ) (F : Factors G d e) : Prop :=
  (∀ r, Slack.Good (F.alice r)) ∧ (∀ j, Slack.Good (F.bob j)) ∧
    0 < tr F ∧ q * tr F < score F

section Continuity
variable {Z : Type} [TopologicalSpace Z]

private lemma continuous_gram {D : Type} [Fintype D] (A : Z → Matrix D D ℂ)
    (h : ∀ i j, Continuous fun z => A z i j) : Continuous fun z => gram (A z) := by
  have hA : Continuous A := continuous_matrix h
  exact hA.matrix_conjTranspose.matrix_mul hA

private lemma continuous_tr (F : Z → Factors G d e)
    (hs : ∀ i j, Continuous fun z => (F z).state i j) :
    Continuous fun z => tr (F z) :=
  Complex.continuous_re.comp (continuous_gram (fun z => (F z).state) hs).matrix_trace

private lemma continuous_score (F : Z → Factors G d e)
    (hs : ∀ i j, Continuous fun z => (F z).state i j)
    (ha : ∀ r a i j, Continuous fun z => (F z).alice r a i j)
    (hb : ∀ j b i k, Continuous fun z => (F z).bob j b i k) :
    Continuous fun z => score (F z) := by
  simp only [score, Finset.expect_eq_sum_div_card]
  apply Continuous.div_const
  apply continuous_finset_sum
  intro t _
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro a _
  apply continuous_finset_sum
  intro b _
  split
  · apply Complex.continuous_re.comp
    apply Continuous.matrix_trace
    apply (continuous_gram (fun z => (F z).state) hs).matrix_mul
    apply continuous_matrix
    intro j k
    exact ((continuous_gram (fun z => (F z).alice (G.draw t) a)
      (ha _ a)).matrix_elem _ _).mul
      ((continuous_gram (fun z => (F z).bob (G.port (G.draw t) i) b)
        (hb _ b)).matrix_elem _ _)
  · exact continuous_const

end Continuity

section Gram
variable {D : Type} [Fintype D]

private lemma gram_smul (c : ℝ) (A : Matrix D D ℂ) :
    gram (c • A) = c^2 • gram A := by
  rw [gram, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq, gram]

private lemma normalized (A : Matrix D D ℂ) (h : 0 < (gram A).trace.re) :
    ∃ ρ : Game.State D, gram A = (gram A).trace.re • ρ.density := by
  let r := (gram A).trace.re
  have hpos : 0 < r := h
  have hreal : (r : ℂ) = (gram A).trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← trace_conjTranspose, gram,
      conjTranspose_mul, conjTranspose_conjTranspose]
  have hpsd : (r⁻¹ • gram A).PosSemidef := by
    rw [← Real.sq_sqrt (inv_nonneg.mpr hpos.le), ← gram_smul]
    exact posSemidef_conjTranspose_mul_self _
  have htr : (r⁻¹ • gram A).trace = 1 := by
    rw [trace_smul, Complex.real_smul, ← hreal, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  refine ⟨⟨_, hpsd, htr⟩, ?_⟩
  change gram A = r • r⁻¹ • gram A
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end Gram

/-- Scale the measurement factors, keeping the state unchanged. -/
private def shrink (F : Factors G d e) (c : ℝ) : Factors G d e where
  state := F.state
  alice r a := c • F.alice r a
  bob j b := c • F.bob j b

private lemma shrink_strict (F : Factors G d e) {q : ℝ} (hq : q < score F) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ q < score (shrink F c) := by
  have h : Continuous fun c => score (shrink F c) := by
    apply continuous_score (shrink F)
    · exact fun _ _ => continuous_const
    · intro r a i j
      simp only [shrink, Matrix.smul_apply]
      exact continuous_id.smul continuous_const
    · intro j b i k
      simp only [shrink, Matrix.smul_apply]
      exact continuous_id.smul continuous_const
  have h1 : shrink F 1 = F := by simp [shrink]
  have hv : ∀ᶠ c in 𝓝[<] (1 : ℝ), q < score (shrink F c) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const h).mem_nhds
      (show q < score (shrink F 1) by rwa [h1]))
  obtain ⟨c, hc, ht⟩ := ((show ∀ᶠ c in 𝓝[<] (1 : ℝ), c ∈ Set.Ioo (0:ℝ) 1
      from Ioo_mem_nhdsLT zero_lt_one).and hv).exists
  exact ⟨c, hc.1, hc.2, ht⟩

/-- Strict feasibility is open for any continuous parameterization of the entries. -/
theorem isOpen_pass {Z : Type} [TopologicalSpace Z] (q : ℝ) (F : Z → Factors G d e)
    (hs : ∀ i j, Continuous fun z => (F z).state i j)
    (ha : ∀ r a i j, Continuous fun z => (F z).alice r a i j)
    (hb : ∀ j b i k, Continuous fun z => (F z).bob j b i k) :
    IsOpen {z | Pass q (F z)} := by
  simp only [Pass, Set.setOf_and, Set.setOf_forall]
  refine IsOpen.inter (isOpen_iInter_of_finite ?_)
    (IsOpen.inter (isOpen_iInter_of_finite ?_) (IsOpen.inter ?_ ?_))
  · exact fun r => Slack.isOpen_good (fun z => (F z).alice r) (ha r)
  · exact fun j => Slack.isOpen_good (fun z => (F z).bob j) (hb j)
  · exact isOpen_lt continuous_const (continuous_tr F hs)
  · exact isOpen_lt (continuous_const.mul (continuous_tr F hs)) (continuous_score F hs ha hb)

private lemma scaled_good {D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
    (A : X → Matrix D D ℂ) (P : Game.POVM D X) (ha : ∀ a, P.effect a = gram (A a))
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) : Slack.Good (fun a => c • A a) := by
  apply Slack.good_of_sum (c := c^2)
  · change ∑ a, gram (c • A a) = _
    simp_rw [gram_smul, ← ha]
    rw [← Finset.smul_sum, P.complete]
  · nlinarith

private lemma pass_of_above (G : LCS) (q : ℝ) (h : q < Game.value G) :
    ∃ d e, 0 < d ∧ 0 < e ∧ ∃ F : Factors G d e, Pass q F := by
  obtain ⟨S, hS⟩ := Game.above_threshold.mp h
  obtain ⟨R, hR⟩ := posSemidef_iff_eq_transpose_mul_self.mp S.state.positive
  choose A hA using fun r a =>
    posSemidef_iff_eq_transpose_mul_self.mp ((S.alice r).positive a)
  choose B hB using fun j b =>
    posSemidef_iff_eq_transpose_mul_self.mp ((S.bob j).positive b)
  let F : Factors G S.aliceDim S.bobDim := ⟨R, A, B⟩
  have ht : tr F = 1 := by
    change (Rᴴ * R).trace.re = 1
    rw [← hR, S.state.trace_one, Complex.one_re]
  have he : score F = Game.score S := by
    simp only [score, F, gram, Game.score, Game.rowWin, Game.win, Game.born, hA, hB, hR]
  obtain ⟨c,hc,hc',hw⟩ := shrink_strict F (show q < score F by rwa [he])
  refine ⟨_, _, S.alicePos, S.bobPos, shrink F c, ?_, ?_, ?_, ?_⟩
  · exact fun r => scaled_good (A r) (S.alice r) (hA r) hc hc'
  · exact fun j => scaled_good (B j) (S.bob j) (hB j) hc hc'
  · change 0 < tr F
    rw [ht]
    exact zero_lt_one
  · change q * tr F < _
    rwa [ht, mul_one]

private lemma above_of_pass {q : ℝ} (hd : 0 < d) (he : 0 < e) (F : Factors G d e)
    (h : Pass q F) : q < Game.value G := by
  obtain ⟨ha, hb, ht, hw⟩ := h
  choose A hA using fun r => Slack.complete (ha r)
  choose B hB using fun j => Slack.complete (hb j)
  obtain ⟨ρ, hρ⟩ := normalized F.state ht
  change gram F.state = tr F • ρ.density at hρ
  let S : Strategy G := ⟨d, e, hd, he, ρ, A, B⟩
  refine Game.above_threshold.mpr ⟨S, ?_⟩
  apply lt_of_mul_lt_mul_right _ ht.le
  apply hw.trans_le
  rw [mul_comm (Game.score S), Game.score, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro t _
  rw [Game.rowWin, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro i _
  rw [Game.win, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  split
  · rw [hρ, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact Slack.born_mono ρ (posSemidef_conjTranspose_mul_self _)
      (posSemidef_conjTranspose_mul_self _) (hA (G.draw t) a) (hB (G.port (G.draw t) i) b)
  · rw [mul_zero]

/-- Exact strict-threshold equivalence, including the case of an unattained supremum.
Both constructions preserve the local dimensions of the witness. -/
theorem above_iff (G : Game.LCS) (q : ℝ) :
    q < Game.value G ↔ ∃ d e, 0 < d ∧ 0 < e ∧ ∃ F : Factors G d e, Pass q F := by
  refine ⟨pass_of_above G q, ?_⟩
  rintro ⟨_, _, hd, he, F, h⟩
  exact above_of_pass hd he F h

end LinearTest.GramGame
