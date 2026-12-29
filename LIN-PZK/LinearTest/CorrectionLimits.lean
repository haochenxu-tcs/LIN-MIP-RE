import LinearTest.Correction

/-!
# Simultaneous control of arbitrary external laws and fixed anchors (P G.3)

A fixed first factor is tested against an independent uniform second factor.
The estimates never infer pointwise control from a uniform average.
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Finset Filter
open scoped Matrix BigOperators Topology Classical
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

section Finite
variable {F n : Type} [Group F] [Fintype F] [Fintype n] [DecidableEq n]

/-- Normalized defect at a specified first factor. -/
def etaAt (X : F → unitaryGroup n ℂ) (h : F) : ℝ :=
  (𝔼 k, ‖(X (h*k)).val - (X h).val * (X k).val‖^2) / Fintype.card n

def pointLaw {G : Type} (x y : G) : ℝ := if x = y then 1 else 0

theorem pointLaw_sum {G : Type} [Fintype G] (x : G) : ∑ y, pointLaw x y = 1 := by
  simp [pointLaw]

theorem pointLaw_nonneg {G : Type} (x y : G) : 0 ≤ pointLaw x y := by
  unfold pointLaw
  split <;> norm_num

theorem etaLaw_pointLaw (X : F → unitaryGroup n ℂ) (h : F) :
    etaLaw X (pointLaw h) = etaAt X h := by
  simp [etaLaw, pointLaw, etaAt, ite_mul]

/-- Weighted normalized squared distance on the new space. -/
def lawError (Y Z : F → unitaryGroup n ℂ) (ν : F → ℝ) : ℝ :=
  ∑ h, ν h * HS.dist₂ (Y h) (Z h)^2

omit [Group F] in
theorem lawError_pointLaw (Y Z : F → unitaryGroup n ℂ) (h : F) :
    lawError Y Z (pointLaw h) = HS.dist₂ (Y h) (Z h)^2 := by
  simp [lawError, pointLaw, ite_mul]

end Finite

section Sequences
variable {F n d : ℕ → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {l : Filter ℕ}
    (X : ∀ i, F i → unitaryGroup (n i) ℂ)
    (Y Z : ∀ i, F i → unitaryGroup (d i) ℂ)

theorem tested_laws (hx : Tendsto (fun i => eta (X i)) l (𝓝 0))
    (hbound : ∀ i (ν : F i → ℝ), (∀ h, 0 ≤ ν h) → (∑ h, ν h) = 1 →
      lawError (Y i) (Z i) ν ≤ 6144 * eta (X i) + 3 * etaLaw (X i) ν)
    (ν : ∀ i, F i → ℝ) (hn : ∀ i h, 0 ≤ ν i h) (hs : ∀ i, ∑ h, ν i h = 1)
    (hν : Tendsto (fun i => etaLaw (X i) (ν i)) l (𝓝 0)) :
    Tendsto (fun i => lawError (Y i) (Z i) (ν i)) l (𝓝 0) := by
  refine squeeze_zero (fun i => sum_nonneg fun h _ => mul_nonneg (hn i h) (sq_nonneg _))
    (fun i => hbound i (ν i) (hn i) (hs i)) ?_
  simpa only [mul_zero, zero_add] using (hx.const_mul 6144).add (hν.const_mul 3)

theorem tested_anchor
    (hbound : ∀ ν : ∀ i, F i → ℝ, (∀ i h, 0 ≤ ν i h) → (∀ i, ∑ h, ν i h = 1) →
      Tendsto (fun i => etaLaw (X i) (ν i)) l (𝓝 0) →
      Tendsto (fun i => lawError (Y i) (Z i) (ν i)) l (𝓝 0))
    (a : ∀ i, F i) (ha : Tendsto (fun i => etaAt (X i) (a i)) l (𝓝 0)) :
    Tendsto (fun i => HS.dist₂ (Y i (a i)) (Z i (a i))) l (𝓝 0) := by
  have hu := hbound (fun i => pointLaw (a i)) (fun i => pointLaw_nonneg _)
    (fun i => pointLaw_sum _) (by simpa only [etaLaw_pointLaw] using ha)
  simp only [lawError_pointLaw] at hu
  simpa only [Real.sqrt_sq (HS.invariant.nonneg _ _), Real.sqrt_zero] using hu.sqrt

end Sequences
end LinearTest.Correction
