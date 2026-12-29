import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count

/-!
# Invariant mass for the chamber extension (P Theorem 4.2, pp. 11–12, 16)

The corrected input to the spectral argument is `MassFloor`. The assertion
is about measurable sets invariant modulo null sets under every panel move.
A finite fiber by itself does not supply a bound on its point masses.
Here the skew product is given the product of the base probability and the
normalized counting measure on a fixed nonempty finite set. The fiber maps
may depend on the base point. No assumption about the cardinality of the
base or of the set of generators is needed.
-/

noncomputable section
namespace LinearTest.ChamberMass

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

variable {X ι : Type*} [MeasurableSpace X]

/-- Invariance modulo null sets is checked separately for each generator. -/
def Invariant (μ : Measure X) (T : ι → X → X) (s : Set X) : Prop :=
  ∀ i, ∀ᵐ x ∂μ, T i x ∈ s ↔ x ∈ s

/-- The invariant-set characterization of ergodicity used on the base. -/
def ErgodicBase (μ : Measure X) (T : ι → X → X) : Prop :=
  ∀ s, MeasurableSet s → Invariant μ T s → μ s = 0 ∨ μ sᶜ = 0

/-- The explicit invariant-set hypothesis of P Theorem 4.2, with positive q
taken to be the order of the finite quotient in the intended application. -/
def MassFloor (μ : Measure X) (T : ι → X → X) (q : ℕ) : Prop :=
  ∀ s, MeasurableSet s → Invariant μ T s → 0 < μ s → 1 / (q : ℝ) ≤ μ.real s

theorem invariant_congr {μ : Measure X} {T S : ι → X → X}
    (h : ∀ i, T i =ᵐ[μ] S i) (s : Set X) : Invariant μ T s ↔ Invariant μ S s := by
  apply forall_congr'
  intro i
  apply eventually_congr
  filter_upwards [h i] with x hx
  rw [hx]

/-- Edits vanishing almost everywhere in the limit preserve the mass bound. -/
theorem massFloor_congr {μ : Measure X} {T S : ι → X → X}
    (h : ∀ i, T i =ᵐ[μ] S i) (q : ℕ) : MassFloor μ T q ↔ MassFloor μ S q := by
  unfold MassFloor
  simp_rw [invariant_congr h]

variable (Q : Type*) [MeasurableSpace Q] [Fintype Q]

/-- Uniform probability on the finite auxiliary coordinate. -/
def uniform : Measure Q := (Fintype.card Q : ℝ≥0∞)⁻¹ • Measure.count

variable {Q} [MeasurableSingletonClass Q]

theorem count_ncard (s : Set Q) : Measure.count s = (s.ncard : ℝ≥0∞) := by
  rw [count_apply_finite s (toFinite s), ncard_eq_toFinset_card s]

theorem uniform_apply (s : Set Q) :
    uniform Q s = (Fintype.card Q : ℝ≥0∞)⁻¹ * s.ncard := by
  rw [uniform, Measure.smul_apply, smul_eq_mul, count_ncard]

instance uniform_probability [Nonempty Q] : IsProbabilityMeasure (uniform Q) := by
  constructor
  rw [uniform_apply, ncard_univ, Nat.card_eq_fintype_card]
  apply ENNReal.inv_mul_cancel _ (ENNReal.natCast_ne_top _)
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

omit [MeasurableSingletonClass Q] in
theorem uniform_ae {p : Q → Prop} : (∀ᵐ a ∂uniform Q, p a) ↔ ∀ a, p a := by
  rw [uniform, ae_smul_measure_iff (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)),
    ae_count_iff]

/-- The permutation may depend on the point and the generator. -/
def skew (T : ι → X → X) (σ : ι → X → Equiv.Perm Q) (i : ι) (z : X × Q) : X × Q :=
  (T i z.1, σ i z.1 z.2)

def fiber (s : Set (X × Q)) (x : X) := Prod.mk x ⁻¹' s

variable [Nonempty Q] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : ι → X → X} {σ : ι → X → Equiv.Perm Q} {s : Set (X × Q)}

omit [IsProbabilityMeasure μ] in
/-- Almost everywhere on the base, the move maps the entire fiber onto
the new fiber. This step uses full support of uniform counting measure. -/
theorem move_fiber (hi : Invariant (μ.prod (uniform Q)) (skew T σ) s) (i : ι) :
    ∀ᵐ x ∂μ, (σ i x) '' fiber s x = fiber s (T i x) := by
  filter_upwards [ae_ae_of_ae_prod (hi i)] with x hx
  have hx' : ∀ a, σ i x a ∈ fiber s (T i x) ↔ a ∈ fiber s x := uniform_ae.mp hx
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (hx' b).mpr hb
  · intro ha
    obtain ⟨b,rfl⟩ := (σ i x).surjective a
    exact ⟨b, (hx' b).mp ha, rfl⟩

omit [IsProbabilityMeasure μ] in
theorem ncard_invariant (hi : Invariant (μ.prod (uniform Q)) (skew T σ) s) (i : ι) :
    ∀ᵐ x ∂μ, (fiber s (T i x)).ncard = (fiber s x).ncard := by
  filter_upwards [move_fiber hi i] with x hx
  rw [← hx, ncard_image_of_injective _ (σ i x).injective]

omit [Nonempty Q] in
/-- The count levels are measurable also on a non-discrete base. -/
theorem level_measurable (hs : MeasurableSet s) (k : ℕ) :
    MeasurableSet {x | (fiber s x).ncard = k} := by
  have h : Measurable (fun x => Measure.count (fiber s x)) :=
    measurable_measure_prodMk_left hs
  have he : {x | (fiber s x).ncard = k} =
      (fun x => Measure.count (fiber s x)) ⁻¹' {(k : ℝ≥0∞)} := by
    ext x
    simp only [mem_setOf, mem_preimage, mem_singleton_iff, count_ncard, Nat.cast_inj]
  rw [he]
  exact h (measurableSet_singleton _)

/-- Ergodicity makes the integer-valued fiber count constant almost everywhere. -/
theorem constant_ncard (herg : ErgodicBase μ T) (hs : MeasurableSet s)
    (hi : Invariant (μ.prod (uniform Q)) (skew T σ) s) :
    ∃ k : ℕ, ∀ᵐ x ∂μ, (fiber s x).ncard = k := by
  have hpos : ∃ k : ℕ, μ {x | (fiber s x).ncard = k} ≠ 0 := by
    by_contra! h
    have hbad : ∀ᵐ x ∂μ, ∀ k : ℕ, (fiber s x).ncard ≠ k := by
      apply ae_all_iff.mpr
      intro k
      rw [ae_iff]
      simpa only [not_not] using h k
    obtain ⟨x,hx⟩ := hbad.exists
    exact hx _ rfl
  obtain ⟨k,hk⟩ := hpos
  have hlevel : Invariant μ T {x | (fiber s x).ncard = k} := by
    intro i
    filter_upwards [ncard_invariant hi i] with x hx
    simp only [mem_setOf, hx]
  exact ⟨k, ae_iff.mpr ((herg _ (level_measurable hs k) hlevel).resolve_left hk)⟩

/-- A direct Fubini calculation. The cardinality is divided by the size of
the full fiber, even if some points are absent from the invariant set. -/
theorem product_mass (hs : MeasurableSet s) {k : ℕ}
    (hc : ∀ᵐ x ∂μ, (fiber s x).ncard = k) :
    (μ.prod (uniform Q)).real s = (k : ℝ) / Fintype.card Q := by
  have he : (fun x => uniform Q (Prod.mk x ⁻¹' s)) =ᵐ[μ]
      fun _ => (Fintype.card Q : ℝ≥0∞)⁻¹ * k := by
    filter_upwards [hc] with x hx
    rw [uniform_apply]
    exact congrArg (fun a : ℕ => (Fintype.card Q : ℝ≥0∞)⁻¹ * a) hx
  rw [measureReal_def, prod_apply hs, lintegral_congr_ae he, lintegral_const,
    measure_univ, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

/-- Mass quantization is stronger than the lower bound required by H1. -/
theorem quantization (herg : ErgodicBase μ T) (hs : MeasurableSet s)
    (hi : Invariant (μ.prod (uniform Q)) (skew T σ) s) :
    ∃ k : ℕ, (∀ᵐ x ∂μ, (fiber s x).ncard = k) ∧
      (μ.prod (uniform Q)).real s = (k : ℝ) / Fintype.card Q := by
  obtain ⟨k,hk⟩ := constant_ncard herg hs hi
  exact ⟨k,hk,product_mass hs hk⟩

/-- This is exactly the additional mass input in the corrected P 4.2. -/
theorem uniform_extension (herg : ErgodicBase μ T) (σ : ι → X → Equiv.Perm Q) :
    MassFloor (μ.prod (uniform Q)) (skew T σ) (Fintype.card Q) := by
  intro s hs hi hpos
  obtain ⟨k, _, he⟩ := quantization herg hs hi
  have hpos' : 0 < (μ.prod (uniform Q)).real s :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hk : k ≠ 0 := by
    rintro rfl
    rw [he, Nat.cast_zero, zero_div] at hpos'
    exact lt_irrefl _ hpos'
  rw [he]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
    (Nat.cast_nonneg _)

/-- Diagonal left translation on the finite quotient, as used on P p. 16. -/
theorem diagonal_extension [Group Q] (herg : ErgodicBase μ T) (a : ι → Q) :
    MassFloor (μ.prod (uniform Q))
      (fun i (z : X × Q) => (T i z.1, a i * z.2)) (Fintype.card Q) :=
  uniform_extension herg (fun i _ => Equiv.mulLeft (a i))

end LinearTest.ChamberMass
