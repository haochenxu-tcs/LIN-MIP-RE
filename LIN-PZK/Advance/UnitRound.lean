import Advance.UnitEstimate

/-! Coordinate reconstruction from actual coherent units and their measured
errors, followed by simultaneous selection along a fixed ultrafilter. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {E : I → Matrix n n ℂ} {t : Finset I}
  {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δ : ℝ}
  {R : I → I → Prop} {W : I → I → Matrix n n ℂ}

open Filter
open scoped Topology
variable {J : Type} [Fintype J] [Nonempty J] {ρ : ℝ}

def unitLoss (ρ : ℝ) :=
  Real.sqrt (100000 * ρ) + 2 * Real.sqrt (8 * ρ^2) +
    2 * Real.sqrt (Real.sqrt (100000 * ρ))

theorem unit_coordinate (v : J → unitaryGroup n ℂ) (b : ℕ)
    (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hs : ∑ i, E i = 1)
    (ht : (1 - ∑ i ∈ t, E i).trace.re ≤ 8 * ρ^2 * Fintype.card n)
    (h : InexactUnits E t (lazyMatrix v ^ b) (Real.sqrt (100000 * ρ)) R W) :
    ∃ C : Subalgebra ℂ (Matrix n n ℂ), starClosed C ∧
      ∀ A, OpBound A 1 → delta (matrixExpectation C A) ((lazyMatrix v ^ b) A) ≤ unitLoss ρ :=
  ⟨h.algebra ho,h.closed ho,fun _ ha =>
    h.global_error he ho hs (Real.sqrt_nonneg _) ht ha (power_bound _ _ ha)⟩

variable {U : Ultrafilter ℕ} {X : ℕ → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem unitLoss_limit {r : ℕ → ℝ} (hr : Tendsto r (U : Filter ℕ) (𝓝 0)) :
    Tendsto (fun i => unitLoss (r i)) (U : Filter ℕ) (𝓝 0) := by
  have h1 : Tendsto (fun i => Real.sqrt (100000 * r i)) (U : Filter ℕ) (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using (hr.const_mul (100000:ℝ)).sqrt
  have h2 : Tendsto (fun i => Real.sqrt (8 * r i^2)) (U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow (show 2 ≠ 0 by decide),mul_zero,Real.sqrt_zero] using
      ((hr.pow 2).const_mul (8:ℝ)).sqrt
  simpa only [unitLoss,Real.sqrt_zero,mul_zero,add_zero] using
    (h1.add (h2.const_mul 2)).add (h1.sqrt.const_mul 2)

omit [Nonempty J] in
theorem select_rounding {b : ℕ → ℕ} {v : J → ∀ i, unitaryGroup (X i) ℂ}
    {loss : ℕ → ℝ} (hl : Tendsto loss (U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (U : Filter ℕ),
      ∃ C : Subalgebra ℂ (Matrix (X i) (X i) ℂ), starClosed C ∧
        ∀ A, OpBound A 1 → delta (matrixExpectation C A)
          ((lazyMatrix (fun j => v j i) ^ b i) A) ≤ loss i) :
    ∃ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ),
      (∀ i, starClosed (C i)) ∧ Rounds U v b C := by
  classical
  let good (i : ℕ) (C : Subalgebra ℂ (Matrix (X i) (X i) ℂ)) :=
    ∀ A, OpBound A 1 → delta (matrixExpectation C A)
      ((lazyMatrix (fun j => v j i) ^ b i) A) ≤ loss i
  have hex (i : ℕ) : ∃ C, starClosed C ∧
      ((∃ D, starClosed D ∧ good i D) → good i C) := by
    by_cases hi : ∃ D, starClosed D ∧ good i D
    · obtain ⟨D,hD,hg⟩ := hi
      exact ⟨D,hD,fun _ => hg⟩
    · exact ⟨⊤,fun _ _ => by simp,fun hh => False.elim (hi hh)⟩
  choose C hc hC using hex
  refine ⟨C,hc,fun ε hε => ?_⟩
  filter_upwards [h,hl.eventually_le_const hε] with i hi he
  exact fun A ha => (hC i hi A ha).trans he

end LinearTest.Internal.Improvement
