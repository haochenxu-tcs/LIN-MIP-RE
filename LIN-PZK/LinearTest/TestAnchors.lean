import LinearTest.TestPoints
import LinearTest.CorrectionLimits

/-!
# Recovering the inputs of representation correction (P §2.1, G.1)

The coverage assumptions are about the distribution of raw words only.
They do not refer to operators or strategies. Multiplication is checked
with an independent uniform right factor, for a uniform left factor, for
each fixed generator, and for the other specified first marginals such
as uniform powers. Anchor words check each fixed generator separately.
-/

noncomputable section
namespace LinearTest.Test
open Atom Words Finset Filter Parity Correction
open scoped BigOperators Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

section Words
variable {I F Γ J : Type} {t : ℕ}

def mulWord [Mul F] (ext : F → I) (h k : F) : W I :=
  [(ext h, true), (ext k, true), (ext (h*k), false)]

def anchorWord (a b : I) : W I := [(a, true), (b, false)]

def rawValue (f : W I → ℝ) : Test I → ℝ
  | .raw w => f w
  | _ => 0

def rawMean (v : Bits t → Test I) (f : W I → ℝ) : ℝ :=
  𝔼 z, rawValue f (v z)

/-- Distributional coverage independent of any matrix assignment. A
constant upper bound C on the inverse branch weights suffices. -/
structure AnchorCoverage [Group Γ] [Group F] [Fintype F] (S : Set Γ) (q : Γ →* F)
    (ext : F → I) (a : Γ → I) (v : Bits t → Test I) (C : ℝ) (ν : J → F → ℝ) : Prop where
  uniform : ∀ f : W I → ℝ, (∀ w, 0 ≤ f w) →
    (𝔼 h, 𝔼 k, f (mulWord ext h k)) ≤ C * rawMean v f
  fixed : ∀ g ∈ S, ∀ f : W I → ℝ, (∀ w, 0 ≤ f w) →
    (𝔼 k, f (mulWord ext (q g) k)) ≤ C * rawMean v f
  anchor : ∀ g ∈ S, ∀ f : W I → ℝ, (∀ w, 0 ≤ f w) →
    f (anchorWord (a g) (ext (q g))) ≤ C * rawMean v f
  laws : ∀ j, ∀ f : W I → ℝ, (∀ w, 0 ≤ f w) →
    (∑ h, ν j h * (𝔼 k, f (mulWord ext h k))) ≤ C * rawMean v f

end Words

section Finite
variable {I A F : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {t : ℕ}
    (Y : I → U r)

def rawError (w : W I) : ℝ := HS.dist₂ (word (orient Y) w) 1 ^ 2

theorem rawError_nonneg (w : W I) : 0 ≤ rawError Y w := sq_nonneg _

theorem rawMean_le (p : ℕ) [Fact p.Prime] (y : I) (v : Bits t → Test I) :
    rawMean v (rawError Y) ≤ average Y p y v := by
  apply expect_le_expect
  intro z _
  cases v z with
  | raw w => exact le_rfl
  | mask _ | second _ _ => exact sq_nonneg _

theorem rawMean_nonneg (v : Bits t → Test I) : 0 ≤ rawMean v (rawError Y) := by
  apply expect_nonneg
  intro z _
  cases v z with
  | raw w => exact rawError_nonneg Y w
  | mask _ | second _ _ => exact le_rfl

private theorem right_cancel (V W : U r) : HS.dist₂ (V * W⁻¹) 1 = HS.dist₂ V W := by
  rw [← HS.invariant.right W, inv_mul_cancel_right, one_mul]

theorem anchor_error (a b : I) :
    rawError Y (anchorWord a b) = HS.dist₂ (Y a) (Y b)^2 := by
  simp [rawError, anchorWord, word, orient, right_cancel]

variable [Group F] [Fintype F] (ext : F → I)

omit [Fintype F] in
theorem multiplication_error (h k : F) :
    rawError Y (mulWord ext h k) =
      ‖(Y (ext (h*k))).val - (Y (ext h)).val * (Y (ext k)).val‖^2 /
        Fintype.card (Pt r) := by
  simp only [rawError, mulWord, word, orient, if_true, Bool.false_eq_true, if_false, mul_one]
  rw [← mul_assoc, right_cancel, HS.invariant.symm, HS.dist₂, div_pow,
    Real.sq_sqrt (by positivity)]
  rfl

theorem uniform_error :
    eta (fun g => Y (ext g)) = 𝔼 h, 𝔼 k, rawError Y (mulWord ext h k) := by
  simp only [eta, multiplication_error, expect_div]

theorem fixed_error (h : F) :
    etaAt (fun g => Y (ext g)) h = 𝔼 k, rawError Y (mulWord ext h k) := by
  simp only [etaAt, multiplication_error, expect_div]

theorem law_error (ν : F → ℝ) :
    etaLaw (fun g => Y (ext g)) ν =
      ∑ h, ν h * (𝔼 k, rawError Y (mulWord ext h k)) := by
  simp only [etaLaw, Finset.sum_div, mul_div_assoc, expect_div, multiplication_error]

end Finite

section Sequence
variable {I A F : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {l : Filter ℕ}
    {Γ : Type} [Group Γ] {S : Set Γ} {J : Type} {t : ℕ → ℕ}

/-- The four analytic hypotheses on external and anchor labels follow
from average compiled error and combinatorial coverage of the raw sampler. -/
theorem anchors (q : ∀ i, Γ →* F i) (ext : ∀ i, F i → I i)
    (anchor : Γ → ∀ i, I i) (Y : ∀ i, I i → U (r i)) (p : ℕ) [Fact p.Prime]
    (y : ∀ i, I i) (v : ∀ i, Bits (t i) → Test (I i)) (C : ℝ) (ν : J → ∀ i, F i → ℝ)
    (hν : ∀ j i h, 0 ≤ ν j i h)
    (hc : ∀ i, AnchorCoverage S (q i) (ext i) (fun a => anchor a i) (v i) C
      (fun j => ν j i))
    (ha : Tendsto (fun i => average (Y i) p (y i) (v i)) l (𝓝 0)) :
    Tendsto (fun i => eta (fun h => Y i (ext i h))) l (𝓝 0) ∧
    (∀ a ∈ S, Tendsto (fun i => etaAt (fun h => Y i (ext i h)) (q i a)) l (𝓝 0)) ∧
    (∀ a ∈ S, Tendsto (fun i => HS.dist₂ (Y i (anchor a i)) (Y i (ext i (q i a)))) l (𝓝 0)) ∧
    (∀ j, Tendsto (fun i => etaLaw (fun h => Y i (ext i h)) (ν j i)) l (𝓝 0)) := by
  have hr := squeeze_zero (fun i => rawMean_nonneg (Y i) (v i))
    (fun i => rawMean_le (Y i) p (y i) (v i)) ha
  have ht := hr.const_mul C
  rw [mul_zero] at ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [uniform_error]
    exact squeeze_zero
      (fun i => expect_nonneg (fun _ _ => expect_nonneg (fun _ _ => rawError_nonneg _ _)))
      (fun i => (hc i).uniform _ (rawError_nonneg _)) ht
  · intro a hs
    simp only [fixed_error]
    exact squeeze_zero (fun i => expect_nonneg (fun _ _ => rawError_nonneg _ _))
      (fun i => (hc i).fixed a hs _ (rawError_nonneg _)) ht
  · intro a hs
    have hb := squeeze_zero (fun i => rawError_nonneg (Y i)
      (anchorWord (anchor a i) (ext i (q i a))))
      (fun i => (hc i).anchor a hs _ (rawError_nonneg _)) ht
    simpa only [anchor_error, Real.sqrt_sq (HS.invariant.nonneg _ _), Real.sqrt_zero] using hb.sqrt
  · intro j
    simp only [law_error]
    exact squeeze_zero (fun i => sum_nonneg (fun g _ => mul_nonneg (hν j i g)
      (expect_nonneg (fun _ _ => rawError_nonneg _ _))))
      (fun i => (hc i).laws j _ (rawError_nonneg _)) ht

end Sequence
end LinearTest.Test
