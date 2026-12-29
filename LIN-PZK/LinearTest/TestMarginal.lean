import LinearTest.TestReplace
import LinearTest.CorrectionLimits

/-!
# Changing the external labels under sampled marginal laws (P G.3)

Every occurrence of a label in the expanded word contributes once,
regardless of its orientation.  The expected counts can be bounded by
a sum of tested measures, including point masses.  Choices at different
locations in the word need not be independent.
-/
noncomputable section
namespace LinearTest.Test
open Atom Words Finset Filter Parity Correction
open scoped BigOperators Topology Classical

section Finite
variable {I A F : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {t : ℕ} (σ : I → Option F)

/-- Keep internal letters and choose the assignment X for external letters. -/
def assign (Y : I → U r) (X : F → U r) (a : I) : U r := (σ a).elim (Y a) X

def tally (w : W I) (h : F) : ℝ :=
  (w.map fun a => if σ a.1 = some h then (1 : ℝ) else 0).sum

def occurrence (p : ℕ) [Fact p.Prime] (y : I) (v : Bits t → Test I) (h : F) : ℝ :=
  𝔼 z, tally σ (compile p y (v z)) h

variable [Fintype F] (Y : I → U r) (X Z : F → U r)

theorem cost_tally (w : W I) :
    cost (assign σ Y X) (assign σ Y Z) w =
      ∑ h, tally σ w h * HS.dist₂ (Z h) (X h)^2 := by
  induction w with
  | nil => simp [cost,tally]
  | cons a w ih =>
    have hs (h : F) : tally σ (a::w) h =
        (if σ a.1 = some h then 1 else 0) + tally σ w h := by simp [tally]
    rw [show cost (assign σ Y X) (assign σ Y Z) (a::w) =
        HS.dist₂ (assign σ Y X a.1) (assign σ Y Z a.1)^2 +
          cost (assign σ Y X) (assign σ Y Z) w from List.sum_cons, ih]
    simp only [hs,add_mul,sum_add_distrib]
    congr 1
    cases ha : σ a.1 with
    | none => simp [assign,ha,HS.invariant.self]
    | some g => simp [assign,ha,ite_mul,HS.invariant.symm (X g) (Z g)]

/-- Occurrence weights need not sum to one. The orientation here matches
the correction estimate, with Z the corrected representation. -/
theorem replacement_law (p : ℕ) [Fact p.Prime] (y : I) (v : Bits t → Test I) :
    replacement (assign σ Y X) (assign σ Y Z) p y v =
      lawError Z X (occurrence σ p y v) := by
  simp only [replacement,cost_tally,expect_sum_comm,← expect_mul,lawError,occurrence]

theorem dominated_law {J : Type} [Fintype J] (C : ℝ) (ν : J → F → ℝ)
    {μ : F → ℝ} (hm : ∀ h, μ h ≤ C * ∑ j, ν j h) :
    lawError Z X μ ≤ C * ∑ j, lawError Z X (ν j) := by
  unfold lawError
  rw [sum_comm (f := fun j h => ν j h * HS.dist₂ (Z h) (X h)^2),mul_sum]
  apply sum_le_sum
  intro h _
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm h) (sq_nonneg _)

end Finite

section Sequences
variable {I A F : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {r : ∀ i, A i → ℕ} [∀ i, Fintype (F i)]
  {J : Type} [Fintype J] {t : ℕ → ℕ} {l : Filter ℕ}
  (σ : ∀ i, I i → Option (F i)) (Y : ∀ i, I i → U (r i))
  (X Z : ∀ i, F i → U (r i)) (p : ℕ) [Fact p.Prime]
  {y : ∀ i, I i} {v : ∀ i, Bits (t i) → Test (I i)}

/-- A fixed finite number of vanishing marginal errors suffices. -/
theorem replacement_marginals (C : ℝ) (ν : J → ∀ i, F i → ℝ)
    (hm : ∀ i h, occurrence (σ i) p (y i) (v i) h ≤ C * ∑ j, ν j i h)
    (he : ∀ j, Tendsto (fun i => lawError (Z i) (X i) (ν j i)) l (𝓝 0)) :
    Tendsto (fun i => replacement (assign (σ i) (Y i) (X i))
      (assign (σ i) (Y i) (Z i)) p (y i) (v i)) l (𝓝 0) := by
  have ht := (tendsto_finset_sum univ (fun j _ => he j)).const_mul C
  simp only [sum_const_zero,mul_zero] at ht
  refine squeeze_zero (fun i => replacement_nonneg _ _ _ _ _) (fun i => ?_) ht
  rw [replacement_law]
  exact dominated_law (X i) (Z i) C (fun j => ν j i) (hm i)

variable {m : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  [∀ i, Group (F i)] {n L : ℕ}

/-- Apply the law estimate from representation correction to bounded
tests, including all inverse and repeated occurrences. -/
theorem replace_anchored (B : ∀ i, F i → Matrix.unitaryGroup (m i) ℂ)
    (hcorrect : ∀ ν : ∀ i, F i → ℝ, (∀ i h, 0 ≤ ν i h) → (∀ i, ∑ h, ν i h = 1) →
      Tendsto (fun i => etaLaw (B i) (ν i)) l (𝓝 0) →
      Tendsto (fun i => lawError (Z i) (X i) (ν i)) l (𝓝 0))
    (C : ℝ) (ν : J → ∀ i, F i → ℝ)
    (hν : ∀ j i h, 0 ≤ ν j i h) (hs : ∀ j i, ∑ h, ν j i h = 1)
    (hm : ∀ i h, occurrence (σ i) p (y i) (v i) h ≤ C * ∑ j, ν j i h)
    (he : ∀ j, Tendsto (fun i => etaLaw (B i) (ν j i)) l (𝓝 0))
    (hn : ∀ i z, Bounded n L (v i z))
    (ha : Tendsto (fun i => average (assign (σ i) (Y i) (X i)) p (y i) (v i)) l (𝓝 0)) :
    Tendsto (fun i => average (assign (σ i) (Y i) (Z i)) p (y i) (v i)) l (𝓝 0) :=
  replace_limit p hn ha (replacement_marginals σ Y X Z p C ν hm
    (fun j => hcorrect (ν j) (hν j) (hs j) (he j)))

end Sequences

end LinearTest.Test
