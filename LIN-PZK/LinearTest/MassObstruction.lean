import LinearTest.ChamberMass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Size of fibers versus mass of invariant sets (P Theorem 4.2)

Two distinct facts are relevant. A two-point extension of an ergodic
system can have an invariant set of mass 1/10. On the other hand, the
mass input holds for variable finite fibers when the conditional measures
charge each of their points by at least 1/q.
-/
noncomputable section
namespace LinearTest.ChamberMass
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

namespace TwoLayer

/-- Identity action on two points of masses 1/10 and 9/10. -/
def weights : Measure Bool :=
  ENNReal.ofReal (1 / 10) • dirac true + ENNReal.ofReal (9 / 10) • dirac false

instance weights_probability : IsProbabilityMeasure weights := by
  constructor
  simp only [weights, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

def projection : Bool → Unit := fun _ => ()

theorem projection_preserving : MeasurePreserving projection weights (dirac ()) := by
  refine ⟨measurable_const, ?_⟩
  unfold projection
  rw [Measure.map_const, measure_univ, one_smul]

theorem ergodic_point : ErgodicBase (dirac ()) (fun _ : Unit => id) := by
  intro s _ _
  by_cases hs : () ∈ s
  · right
    simp [dirac_apply, hs]
  · left
    simp [dirac_apply, hs]

theorem small_mass : weights {true} = ENNReal.ofReal (1 / 10) := by
  simp [weights, dirac_apply]

theorem small_real : weights.real {true} = 1 / 10 := by
  rw [measureReal_def, small_mass, ENNReal.toReal_ofReal (by norm_num)]

theorem fails_massFloor : ¬ MassFloor weights (fun _ : Unit => id) 2 := by
  intro h
  have hp : 0 < weights {true} := by
    rw [small_mass, ENNReal.ofReal_pos]
    norm_num
  have ha := h _ (measurableSet_singleton true) (fun _ => ae_of_all _ (fun _ => Iff.rfl)) hp
  rw [small_real] at ha
  norm_num at ha

/-- A probability-preserving factor map intertwines the generators. Both
actions preserve their probabilities, the base is ergodic, and every fiber
has size two. Nevertheless the proposed lower bound fails. -/
theorem counterexample :
    IsProbabilityMeasure weights ∧ IsProbabilityMeasure (dirac ()) ∧
    MeasurePreserving projection weights (dirac ()) ∧
    MeasurePreserving (id : Bool → Bool) weights weights ∧
    MeasurePreserving (id : Unit → Unit) (dirac ()) (dirac ()) ∧
    Function.Surjective projection ∧
    (∀ y, projection (id y) = id (projection y)) ∧
    (∀ u : Unit, (projection ⁻¹' {u}).ncard = 2) ∧
    ErgodicBase (dirac ()) (fun _ : Unit => id) ∧
    ¬ MassFloor weights (fun _ : Unit => id) 2 := by
  refine ⟨inferInstance, inferInstance, projection_preserving, MeasurePreserving.id _,
    MeasurePreserving.id _, ?_, fun _ => rfl, ?_, ergodic_point, fails_massFloor⟩
  · intro u
    exact ⟨true, Subsingleton.elim _ _⟩
  · intro u
    have h : projection ⁻¹' {u} = univ := eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
    rw [h, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Indicator of the small invariant layer. -/
def small : Bool → ℝ := ({true} : Set Bool).indicator 1

theorem small_nonneg (x : Bool) : 0 ≤ small x := by
  cases x <;> simp [small]

/-- Even the H1 inequality itself fails for any walk fixing this
indicator, including the identity walk. This is an obstruction to
deducing H1 solely from the extension condition, not a chamber example. -/
theorem h1_obstruction {lam : ℝ} (hl : lam < 4 / 5) (M : (Bool → ℝ) → Bool → ℝ)
    (hM : M small = small) :
    2 * (∫ x, small x ∂weights) ^ 2 + lam * (∫ x, small x ^ 2 ∂weights) <
      ∫ x, small x * M small x ∂weights := by
  have ha : (∫ x, small x ∂weights) = 1 / 10 := by
    unfold small
    rw [integral_indicator_one (measurableSet_singleton _), small_real]
  have hsq (x : Bool) : small x ^ 2 = small x := by cases x <;> simp [small]
  simp_rw [hM, ← sq, hsq]
  rw [ha]
  linarith

/-- On the identity walk the bad indicator is fixed without any hypothesis. -/
theorem identity_walk_fails {lam : ℝ} (hl : lam < 4 / 5) :
    2 * (∫ x, small x ∂weights) ^ 2 + lam * (∫ x, small x ^ 2 ∂weights) <
      ∫ x, small x * id small x ∂weights :=
  h1_obstruction hl id rfl

end TwoLayer

section Conditional

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {T : ι → X → X} {S : ι → Y → Y}
  {π : Y → X} {κ : X → Measure Y} {q : ℕ}

/-- A null exception under a mixture is null on almost every section.
No measurability of the exceptional set is required. -/
theorem ae_sections (hm : ∀ s, MeasurableSet s → Measurable fun x => κ x s)
    (hdis : ∀ s, MeasurableSet s → ν s = ∫⁻ x, κ x s ∂μ) {P : Y → Prop}
    (h : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, P y := by
  obtain ⟨t, ht, ht', h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [hdis _ ht', lintegral_eq_zero_iff (hm _ ht')] at h0
  filter_upwards [h0] with x hx
  exact ae_iff.mpr (measure_mono_null ht hx)

omit [MeasurableSpace X] in
/-- Pointwise full support makes a positive conditional section equivalent
to a nonempty fiber intersection. -/
theorem positive_iff_hits {x : X} {ρ : Measure Y} (s : Set Y)
    (hs : ∀ᵐ y ∂ρ, π y = x) (ha : ∀ y, π y = x → (q : ℝ≥0∞)⁻¹ ≤ ρ {y}) :
    0 < ρ s ↔ ∃ y ∈ s, π y = x := by
  constructor
  · intro hp
    by_contra h
    have hsub : s ⊆ {y | ¬ π y = x} := fun y hy he => h ⟨y,hy,he⟩
    exact hp.ne' (measure_mono_null hsub (ae_iff.mp hs))
  · rintro ⟨y,hy,he⟩
    exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top q))
      ((ha y he).trans (measure_mono (singleton_subset_iff.mpr hy)))

omit [MeasurableSpace X] in
theorem all_fiber_of_ae {x : X} {ρ : Measure Y}
    (ha : ∀ y, π y = x → (q : ℝ≥0∞)⁻¹ ≤ ρ {y})
    {P : Y → Prop} (h : ∀ᵐ y ∂ρ, P y) :
    ∀ y, π y = x → P y := by
  intro y he
  by_contra hy
  have hh : ρ {y} = 0 := measure_mono_null (singleton_subset_iff.mpr hy) (ae_iff.mp h)
  exact not_le_of_gt (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top q)) ((ha y he).trans_eq hh)

/-- A version with variable fiber sizes. The measure on Y disintegrates
over the base into measures supported on the actual fibers. Each fiber
point has conditional mass at least 1/q. It suffices that the generators
map almost every fiber onto its corresponding fiber. -/
theorem conditional_extension [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (herg : ErgodicBase μ T) (ht : ∀ i, MeasurePreserving (T i) μ μ)
    (hm : ∀ s, MeasurableSet s → Measurable fun x => κ x s)
    (hdis : ∀ s, MeasurableSet s → ν s = ∫⁻ x, κ x s ∂μ)
    (hsupp : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, π y = x)
    (hmin : ∀ᵐ x ∂μ, ∀ y, π y = x → (q : ℝ≥0∞)⁻¹ ≤ κ x {y})
    (hmove : ∀ i, ∀ᵐ x ∂μ, S i '' (π ⁻¹' {x}) = π ⁻¹' {T i x}) :
    MassFloor ν S q := by
  intro s hs hi hp
  let b := {x | 0 < κ x s}
  have hb : MeasurableSet b := measurableSet_lt measurable_const (hm s hs)
  have hit : ∀ᵐ x ∂μ, x ∈ b ↔ ∃ y ∈ s, π y = x := by
    filter_upwards [hsupp, hmin] with x hx hx'
    exact positive_iff_hits s hx hx'
  have inv : Invariant μ T b := by
    intro i
    filter_upwards [hit, (ht i).quasiMeasurePreserving.ae hit, hmin, hmove i,
      ae_sections hm hdis (hi i)] with x hx hx' ha hmv he
    have hall : ∀ y, π y = x → (S i y ∈ s ↔ y ∈ s) := all_fiber_of_ae ha he
    rw [hx', hx]
    constructor
    · rintro ⟨z,hz,hπ⟩
      have hmem : z ∈ S i '' (π ⁻¹' {x}) := hmv.symm ▸
        (show z ∈ π ⁻¹' {T i x} from hπ)
      obtain ⟨y,hy,rfl⟩ := hmem
      exact ⟨y, (hall y hy).mp hz, hy⟩
    · rintro ⟨y,hy,hπ⟩
      refine ⟨S i y, (hall y hπ).mpr hy, ?_⟩
      have hz : S i y ∈ S i '' (π ⁻¹' {x}) := ⟨y,hπ,rfl⟩
      rw [hmv] at hz
      exact hz
  have hpos : μ b ≠ 0 := by
    intro hz
    apply hp.ne'
    rw [hdis _ hs, lintegral_eq_zero_iff (hm _ hs)]
    have hbad : ∀ᵐ x ∂μ, x ∉ b := ae_iff.mpr (by simpa using hz)
    filter_upwards [hbad] with x hx
    exact nonpos_iff_eq_zero.mp (not_lt.mp hx)
  have hfull : ∀ᵐ x ∂μ, x ∈ b := mem_ae_iff.mpr ((herg _ hb inv).resolve_left hpos)
  have hlow : ∀ᵐ x ∂μ, (q : ℝ≥0∞)⁻¹ ≤ κ x s := by
    filter_upwards [hfull, hit, hmin] with x hx he ha
    obtain ⟨y,hy,hπ⟩ := he.mp hx
    exact (ha _ hπ).trans (measure_mono (singleton_subset_iff.mpr hy))
  have hle : (q : ℝ≥0∞)⁻¹ ≤ ν s := by
    rw [hdis _ hs]
    simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono_ae hlow
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, measureReal_def] using
    ENNReal.toReal_mono (measure_ne_top ν s) hle

/-- Normalized counting on nonempty fibers of size at most q provides
the point-mass bound, allowing the size to depend on the base point. -/
theorem finite_uniform_extension [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [MeasurableSingletonClass Y]
    (herg : ErgodicBase μ T) (ht : ∀ i, MeasurePreserving (T i) μ μ)
    (hm : ∀ s, MeasurableSet s → Measurable fun x => κ x s)
    (hdis : ∀ s, MeasurableSet s → ν s = ∫⁻ x, κ x s ∂μ)
    (hu : ∀ᵐ x ∂μ, ∃ L : Finset Y, (↑L : Set Y) = π ⁻¹' {x} ∧
      0 < L.card ∧ L.card ≤ q ∧
      κ x = (L.card : ℝ≥0∞)⁻¹ • Measure.count.restrict (↑L : Set Y))
    (hmove : ∀ i, ∀ᵐ x ∂μ, S i '' (π ⁻¹' {x}) = π ⁻¹' {T i x}) :
    MassFloor ν S q := by
  refine conditional_extension herg ht hm hdis ?_ ?_ hmove
  · filter_upwards [hu] with x hx
    obtain ⟨L, he, _, _, hk⟩ := hx
    rw [hk, ae_smul_measure_iff (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))]
    filter_upwards [ae_restrict_mem L.measurableSet] with y hy
    rw [he] at hy
    exact hy
  · filter_upwards [hu] with x hx
    obtain ⟨L, he, _, hq, hk⟩ := hx
    intro y hy
    have hmem : y ∈ (↑L : Set Y) := by rw [he]; exact hy
    rw [hk, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hmem), Measure.count_singleton, mul_one,
      ENNReal.inv_le_inv]
    exact_mod_cast hq

end Conditional
end LinearTest.ChamberMass
