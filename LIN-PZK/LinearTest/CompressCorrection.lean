import LinearTest.PolarCorrection
import LinearTest.WeightedCorrection

/-!
# Compressing a representation to a nearby invariant projection (P G.1)

The range of the invariant projection is given by a rectangular isometry W.
Compression of the old isometry V yields X = Wᴴ V, and its polar completion
costs at most tr(1 − Xᴴ X). The dimension increase is bounded by the squared
distance of the two projections, without a factor depending on group size.
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Finset
open scoped Matrix BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {F m n d z : Type} [Group F]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype d] [DecidableEq d] [Fintype z] [DecidableEq z]

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
private theorem gram_loss {W : Matrix m d ℂ} (hW : Wᴴ * W = 1) (A : Matrix m n ℂ) :
    (A - W * (Wᴴ * A))ᴴ * (A - W * (Wᴴ * A)) = Aᴴ * A - (Wᴴ * A)ᴴ * (Wᴴ * A) := by
  have he : Wᴴ * (A - W * (Wᴴ * A)) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, sub_self]
  rw [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_assoc _ Wᴴ, he,
    Matrix.mul_zero, sub_zero, Matrix.mul_sub, ← Matrix.mul_assoc Aᴴ, conjTranspose_mul,
    conjTranspose_conjTranspose]

omit [DecidableEq m] [DecidableEq n] in
private theorem contract_sq {W : Matrix m d ℂ} (hW : Wᴴ * W = 1) (A : Matrix m n ℂ) :
    ‖Wᴴ * A‖^2 ≤ ‖A‖^2 := by
  have h := sq_nonneg ‖A - W * (Wᴴ * A)‖
  rw [HS.sq_trace, gram_loss hW, trace_sub, Complex.sub_re, ← HS.sq_trace,
    ← HS.sq_trace] at h
  exact sub_nonneg.mp h

omit [DecidableEq m] in
private theorem projection_distance (W : Matrix m d ℂ) (V : Matrix m n ℂ)
    (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1) :
    ‖W * Wᴴ - V * Vᴴ‖^2 =
      (Fintype.card d : ℝ) + Fintype.card n - 2 * ‖Wᴴ * V‖^2 := by
  have hw : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  have hv : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have htr : (W * Wᴴ * (V * Vᴴ)).trace.re = ‖Wᴴ * V‖^2 := by
    rw [← Matrix.mul_assoc, trace_mul_comm, HS.sq_trace, conjTranspose_mul,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [HS.sq_trace, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, hw, hv, trace_sub, trace_sub, trace_sub,
    trace_mul_comm (V * Vᴴ) (W * Wᴴ), trace_mul_comm W Wᴴ, trace_mul_comm V Vᴴ, hW, hV]
  simp only [Complex.sub_re, htr, trace_one, Complex.natCast_re]
  ring

private theorem rank_defect {T : Matrix d n ℂ} (hT : Tᴴ * T = 1) :
    ‖1 - T * Tᴴ‖^2 = (Fintype.card d : ℝ) - Fintype.card n := by
  have hh : T * Tᴴ * (T * Tᴴ) = T * Tᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hT, Matrix.one_mul]
  rw [HS.sq_trace, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, hh, sub_self, sub_zero, trace_sub, trace_mul_comm, hT]
  simp only [Complex.sub_re, trace_one, Complex.natCast_re]

/-- Compress the representation to the range of W. The intertwining
identity concerns all columns, including those outside the range. -/
theorem restrict_rep (π : F →* unitaryGroup m ℂ) (W : Matrix m d ℂ)
    (hW : Wᴴ * W = 1)
    (hc : ∀ g, (π g).val * (W * Wᴴ) = W * Wᴴ * (π g).val) :
    ∃ σ : F →* unitaryGroup d ℂ, ∀ g, (σ g).val * Wᴴ = Wᴴ * (π g).val := by
  let B (g : F) := Wᴴ * (π g).val * W
  have hi (g : F) : B g * Wᴴ = Wᴴ * (π g).val := by
    unfold B
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hW, Matrix.one_mul]
  have ho : B 1 = 1 := by
    unfold B
    rw [map_one]
    change Wᴴ * 1 * W = _
    rw [Matrix.mul_one, hW]
  have hm (g h : F) : B (g*h) = B g * B h := by
    change B (g*h) = B g * (Wᴴ * (π h).val * W)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi]
    unfold B
    rw [map_mul]
    change Wᴴ * ((π g).val * (π h).val) * W = _
    rw [← Matrix.mul_assoc]
  have hu (g : F) : (B g)ᴴ * B g = 1 := by
    have he : (B g)ᴴ = B g⁻¹ := by
      unfold B
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, map_inv,
        ← Matrix.mul_assoc]
      rfl
    rw [he, ← hm, inv_mul_cancel, ho]
  exact ⟨{ toFun := fun g => ⟨B g, hu g, Matrix.mul_eq_one_comm.mp (hu g)⟩
           map_one' := Subtype.ext ho
           map_mul' := fun g h => Subtype.ext (hm g h) }, hi⟩

/-- Add a trivial representation to the new zero singular directions. -/
def add_trivial (z : Type) [Fintype z] [DecidableEq z] (σ : F →* unitaryGroup d ℂ) :
    F →* unitaryGroup (d ⊕ z) ℂ where
  toFun g := by
    let A := fromBlocks (σ g).val 0 0 (1 : Matrix z z ℂ)
    have he : (σ g).valᴴ * (σ g).val = 1 := (σ g).property.1
    have ha : Aᴴ * A = 1 := by
      simp only [A, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
        fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
        add_zero, zero_add, he, fromBlocks_one]
    exact ⟨A, ha, Matrix.mul_eq_one_comm.mp ha⟩
  map_one' := by
    apply Subtype.ext
    change fromBlocks (σ 1).val 0 0 (1 : Matrix z z ℂ) = 1
    rw [map_one]
    exact fromBlocks_one
  map_mul' g h := by
    apply Subtype.ext
    change fromBlocks (σ (g*h)).val 0 0 (1 : Matrix z z ℂ) =
      fromBlocks (σ g).val 0 0 (1 : Matrix z z ℂ) * fromBlocks (σ h).val 0 0 1
    rw [map_mul, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
    rfl

omit [DecidableEq n] in
private theorem add_trivial_comp (π : F →* unitaryGroup m ℂ) (W : Matrix m d ℂ)
    (hW : Wᴴ * W = 1) (σ : F →* unitaryGroup d ℂ)
    (hi : ∀ g, (σ g).val * Wᴴ = Wᴴ * (π g).val) (V : Matrix m n ℂ)
    (U : Matrix n n ℂ) (g : F) :
    ‖(add_trivial z σ g).val * fromRows (Wᴴ * V) 0 - fromRows (Wᴴ * V) 0 * U‖^2 ≤
      ‖(π g).val * V - V * U‖^2 := by
  have he : (add_trivial z σ g).val * fromRows (Wᴴ * V) 0 - fromRows (Wᴴ * V) 0 * U =
      fromRows (Wᴴ * ((π g).val * V - V * U)) 0 := by
    change fromBlocks (σ g).val 0 0 (1 : Matrix z z ℂ) * fromRows (Wᴴ * V) 0 -
      fromRows (Wᴴ * V) 0 * U = _
    rw [fromBlocks_mul_fromRows, fromRows_mul, ← Matrix.mul_assoc, hi, Matrix.mul_sub]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_assoc]
    ext (i|i) j <;> simp
  rw [he, HS.sq_trace, star_rows, fromCols_mul_fromRows, Matrix.mul_zero, add_zero,
    ← HS.sq_trace]
  exact contract_sq hW _

omit [DecidableEq m] in
/-- Fit the old space to the invariant subspace with zero columns
completed by extra coordinates. -/
theorem fitted_isometry (W : Matrix m d ℂ) (V : Matrix m n ℂ)
    (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1) :
    ∃ (z : Type) (_ : Fintype z) (_ : DecidableEq z) (T : Matrix (d ⊕ z) n ℂ),
      Tᴴ * T = 1 ∧ Fintype.card n ≤ Fintype.card (d ⊕ z) ∧
      (Fintype.card (d ⊕ z) : ℝ) - Fintype.card n ≤ ‖W * Wᴴ - V * Vᴴ‖^2 ∧
      ‖T - fromRows (Wᴴ * V) 0‖^2 ≤ ‖W * Wᴴ - V * Vᴴ‖^2 := by
  let C := V - W * (Wᴴ * V)
  have hc : Cᴴ * C = 1 - (Wᴴ * V)ᴴ * (Wᴴ * V) := by
    unfold C
    rw [gram_loss hW, hV]
  have he : ‖C‖ ^ 2 = (Fintype.card n : ℝ) - ‖Wᴴ * V‖ ^ 2 := by
    rw [HS.sq_trace, hc, trace_sub, Complex.sub_re, trace_one, Complex.natCast_re,
      ← HS.sq_trace]
  have hd : ‖Wᴴ * V‖ ^ 2 ≤ (Fintype.card d : ℝ) := by
    rw [← Matrix.frobenius_norm_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    exact (contract_sq hV W).trans (by rw [HS.sq_trace, hW, trace_one, Complex.natCast_re])
  obtain ⟨z, fz, dz, T, hT, hz, hmove⟩ := polar_completion (Wᴴ * V) C hc
  refine ⟨z, fz, dz, T, hT, ?_, ?_, ?_⟩
  · have h := sq_nonneg ‖1 - T * Tᴴ‖
    rw [rank_defect hT] at h
    exact_mod_cast sub_nonneg.mp h
  · rw [Fintype.card_sum, Nat.cast_add, projection_distance W V hW hV]
    linarith only [hz, he]
  · rw [projection_distance W V hW hV]
    linarith only [he, hd, hmove]

/-- Compress the exact action to the invariant range and add only the
zero singular directions. The conclusion is pointwise in the group
element and does not require that U respect products. -/
theorem compress (U : F → unitaryGroup n ℂ) (π : F →* unitaryGroup m ℂ)
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (W : Matrix m d ℂ) (hW : Wᴴ * W = 1)
    (hc : ∀ g, (π g).val * (W * Wᴴ) = W * Wᴴ * (π g).val) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (ρ : F →* unitaryGroup D ℂ)
      (T : Matrix D n ℂ) (hT : Tᴴ * T = 1),
      Fintype.card n ≤ Fintype.card D ∧
      (Fintype.card D : ℝ) - Fintype.card n ≤ ‖W * Wᴴ - V * Vᴴ‖^2 ∧
      ∀ g, ‖(ρ g).val - (pad T hT (U g)).val‖^2 ≤
        24 * ‖W * Wᴴ - V * Vᴴ‖^2 + 4 * ‖(π g).val * V - V * (U g).val‖^2 := by
  obtain ⟨z, fz, dz, T, hT, hl, hu, ht⟩ := fitted_isometry W V hW hV
  obtain ⟨σ, hi⟩ := restrict_rep π W hW hc
  refine ⟨d ⊕ z, inferInstance, inferInstance, add_trivial z σ, T, hT, hl, hu, ?_⟩
  intro g
  refine (padded_bound T hT (fromRows (Wᴴ * V) 0) (add_trivial z σ g) (U g)).trans ?_
  rw [rank_defect hT]
  have he := add_trivial_comp (z := z) π W hW σ hi V (U g).val g
  linarith only [hu, ht, he]

end LinearTest.Correction
