import LinearTest.MarkerWord
import LinearTest.PhaseRank
import LinearTest.WordSequence

/-!
# A nonvanishing marker for the same near-perfect parity strategies

Every covered multiplication relator is controlled by the sampled mean.
The codimension estimate survives perturbation to any nearby unitary, even
if the rank changes. No diagonal form, phase partition or exact marker
representation is required.
-/
noncomputable section
namespace LinearTest.WordGame
open Matrix Filter Parity HS
open scoped MatrixGroups Topology

variable {R : Type} [CommRing R] {c : ℝ}

namespace Native
variable {I : Type} {t : ℕ} (A : Native I)

/-- All matrices remain in the space of the extracted tuple. -/
abbrev Mat := letI := A.finite; letI := A.decEq; ↥(unitaryGroup A.n ℂ)

def phaseError (a : SL(2,R) → List I) (D : A.Mat) : ℝ :=
  letI := A.finite
  letI := A.decEq
  dist₂ (MarkerWord.rho A.Y a (Signal.upper R)) D

def mass (D : A.Mat) : ℝ :=
  letI := A.finite
  letI := A.decEq
  ((D.val - 1).rank : ℝ) / Fintype.card A.n

theorem lower {w : Bits t → List I} {a : SL(2,R) → List I} {i : I}
    (hc : 0 < c) (hcov : MarkerWord.Covers w a c) (hi : a (Signal.center R) = [i])
    (D : A.Mat) :
    (max 0 (2 - (9 * Real.sqrt (A.wordError w / c) +
      Real.sqrt (A.pinError (some i)) + 6 * A.phaseError a D)))^2 / 144 ≤ A.mass D := by
  letI := A.finite
  letI := A.decEq
  letI : Nonempty A.n := Fintype.card_pos_iff.mp A.positive
  have h := MarkerWord.pinned A.Y A.involutive hc hcov hi
  have ht := invariant.triangle (MarkerWord.rho A.Y a (Signal.upper R)) D 1
  dsimp only [wordError,pinError,phaseError,mass]
  rw [Real.sqrt_sq (invariant.nonneg _ _)]
  have he := PhaseRank.dist_sq_le_rank D
  rw [mul_div_assoc] at he
  have hh : max 0 (2 - (9 * Real.sqrt (A.wordError w / c) +
      dist₂ (A.Y i) Signal.negId + 6 * A.phaseError a D)) ≤ 6 * dist₂ D 1 := by
    apply max_le (mul_nonneg (by norm_num) (invariant.nonneg _ _))
    unfold wordError phaseError
    linarith only [h,ht]
  have hsq := pow_le_pow_left₀ (le_max_left _ _) hh 2
  dsimp only [wordError,phaseError] at hsq
  linarith only [hsq, he]

end Native

theorem marker_sequence {I : ℕ → Type} [∀ m, Fintype (I m)] {t : ℕ → ℕ}
    (L : ℕ) (w : ∀ m, Bits (t m) → List (I m)) (i : ∀ m, I m)
    (hw : ∀ m z, (w m z).length ≤ L) (a : ∀ m, SL(2,R) → List (I m))
    (hc : 0 < c) (hcov : ∀ m, MarkerWord.Covers (w m) (a m) c)
    (hi : ∀ m, a m (Signal.center R) = [i m])
    (S : ∀ m, Game.Strategy (game L (w m) (some (i m))))
    (hS : Tendsto (fun m => 1 - Game.score (S m)) atTop (𝓝 0)) :
    ∃ A : ∀ m, Native (I m),
      Tendsto (fun m => (A m).wordError (w m)) atTop (𝓝 0) ∧
      Tendsto (fun m => (A m).pinError (some (i m))) atTop (𝓝 0) ∧
      ∀ D : ∀ m, (A m).Mat,
        Tendsto (fun m => (A m).phaseError (a m) (D m)) atTop (𝓝 0) →
        ∀ b : ℝ, b < 1 / 36 → ∀ᶠ m in atTop, b < (A m).mass (D m) := by
  obtain ⟨A,hA,hp⟩ := sequence L w (fun m => some (i m)) hw S hS
  refine ⟨A,hA,hp,fun D hD b hb => ?_⟩
  have hx := (((hA.div_const c).sqrt.const_mul 9).add hp.sqrt).add (hD.const_mul 6)
  have hy := (((tendsto_const_nhds (x := (0:ℝ))).max
    ((tendsto_const_nhds (x := (2:ℝ))).sub hx)).pow 2).div_const 144
  norm_num only [zero_div,Real.sqrt_zero,mul_zero,zero_add,sub_zero,
    max_eq_right (show (0:ℝ) ≤ 2 by norm_num)] at hy
  have ht := hy.eventually (lt_mem_nhds hb)
  filter_upwards [ht] with m hm
  exact lt_of_lt_of_le hm ((A m).lower hc (hcov m) (hi m) (D m))

end LinearTest.WordGame
