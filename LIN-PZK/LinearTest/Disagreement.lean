import LinearTest.Measurement
import LinearTest.Rounding
import LinearTest.Telescope

/-!
# From two projective bit measurements to shared tracial reflections

D is a pure state's coefficient matrix. Bob measures the transpose of the
spectral projections for Y, in agreement with the convention of Measurement.
No purity, diagonal or normalization condition is needed for the algebraic
identity. Normalization and the Schmidt basis enter the common-cut theorem.
-/

noncomputable section
namespace LinearTest.Disagreement
open Matrix Finset Measurement
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Sum of the two Born masses with mismatching output bits. -/
def loss (D A Y : Mat m) : ℝ :=
  mass (proj A false * D * (bob Y true)ᵀ) +
  mass (proj A true * D * (bob Y false)ᵀ)

theorem identity (D : Mat m) {A : Mat m} (hA : Reflection A) (Y : Mat m) :
    ‖A * D - D * Y‖^2 = 4 * loss D A Y := by
  let R := proj A false * D * proj Y true
  let S := proj A true * D * proj Y false
  have ho : Rᴴ * S = 0 := by
    unfold R S
    rw [conjTranspose_mul, conjTranspose_mul, proj_herm hA]
    have hh : proj A false * proj A true = 0 := by simp [proj_mul hA]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (proj A false) (proj A true),
      hh, Matrix.zero_mul, Matrix.mul_zero]
  have ho' := congrArg Matrix.conjTranspose ho
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at ho'
  have hd : A * D - D * Y = (R - S) + (R - S) := by
    unfold R S
    simp [proj, signed, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul]
    module
  have hcost : loss D A Y = mass R + mass S := by
    simp only [loss, bob, transpose_transpose]
    rfl
  rw [hd, HS.sq_trace, hcost]
  simp only [mass, conjTranspose_add, conjTranspose_sub, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, ho, ho', sub_zero, zero_sub,
    trace_sub, trace_neg, trace_add, Complex.sub_re, Complex.add_re, Complex.neg_re]
  ring


theorem as_reflection {U : Matrix.unitaryGroup m ℂ} (hu : U * U = 1) :
    Reflection U.val := by
  have hsq : U.val * U.val = 1 := congrArg Subtype.val hu
  have hi : U.valᴴ * U.val = 1 := U.property.1
  refine ⟨?_, hsq⟩
  calc
    _ = U.valᴴ * (U.val * U.val) := by rw [hsq, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]

/-- The Schmidt coefficient matrix has unit mass. -/
theorem schmidt_state {d : m → ℝ} (hn : ∑ i, (d i)^2 = 1) :
    mass (diagonal (fun i => (d i : ℂ))) = 1 := by
  rw [mass_entries]
  simpa [diagonal_apply, apply_ite (fun x : ℂ => ‖x‖),
    ite_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hn

/-- Common-cut theorem in terms of the physical disagreement probability and
the normalized rectangular intertwiners used by the row telescoping lemmas.
The same output reflection is used at every occurrence of a variable. -/
theorem rounded_gap {K J : Type*} [Fintype K] (port : K → J)
    {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) (hn : ∑ i, (d i)^2 = 1)
    {A : K → Matrix.unitaryGroup m ℂ} {Y : J → Matrix.unitaryGroup m ℂ}
    (hA : ∀ k, A k * A k = 1) (hY : ∀ j, Y j * Y j = 1)
    {μ : K → ℝ} (hμ : ∀ k, 0 ≤ μ k) (ht : ∑ k, μ k = 1)
    {ε : ℝ} (hε : (∑ k, μ k * loss (diagonal (fun i => (d i : ℂ)))
      (A k).val (Y (port k)).val) ≤ ε) :
    ∃ t ∈ Schmidt.spectrum d, 0 < t ∧ 0 < Fintype.card {i // t ≤ (d i)^2} ∧
      ∃ U : J → Matrix.unitaryGroup {i // t ≤ (d i)^2} ℂ,
        (∀ j, U j * U j = 1) ∧
        let V := Rounding.incl (fun i => t ≤ (d i)^2)
        Vᴴ * V = 1 ∧
        (∑ k, μ k * (HS.gap V (A k) (U (port k)))^2) ≤
          16 * ε + 8 * Real.sqrt (2 * ε) := by
  let D := diagonal (fun i => (d i : ℂ))
  have he : (∑ k, μ k * ‖(A k).val * D - D * (Y (port k)).val‖^2) ≤ 4 * ε := by
    calc
      _ = 4 * (∑ k, μ k * loss D (A k).val (Y (port k)).val) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [identity D (as_reflection (hA k)), mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hε (by norm_num)
  obtain ⟨t, ts, tp, hr, U, hu, hv, hgap⟩ :=
    Rounding.common_reflections port hd hn
      (A := fun k => (A k).val) (Y := fun j => (Y j).val)
      (fun k => (as_reflection (hA k)).herm)
      (fun j => (as_reflection (hY j)).herm)
      (fun j => (as_reflection (hY j)).sq) hμ ht he
  refine ⟨t, ts, tp, hr, U, hu, hv, ?_⟩
  have hp : (0 : ℝ) < Fintype.card {i // t ≤ (d i)^2} := by exact_mod_cast hr
  have hs : Real.sqrt (2 * (4 * ε)) = 2 * Real.sqrt (2 * ε) := by
    rw [show 2 * (4 * ε) = 2^2 * (2 * ε) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  simp only [HS.gap, div_pow, Real.sq_sqrt hp.le, ← mul_div_assoc, ← sum_div]
  apply (div_le_iff₀ hp).mpr
  refine hgap.trans_eq ?_
  rw [hs]
  ring

end LinearTest.Disagreement
