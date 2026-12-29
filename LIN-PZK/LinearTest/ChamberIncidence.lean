import LinearTest.ChamberMass
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# From invariant vertex functions to invariant chamber sets (P Theorem 4.2)

Use the chamber law μ, choose one of three vertices uniformly and then choose
one of its two partners uniformly. The walk and vertex measure are specified
by this experiment. Each panel move retains at least one vertex almost
everywhere. No pointwise membership assumption on null sets is made.
-/
noncomputable section
namespace LinearTest.ChamberIncidence

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

variable {X V ι : Type*} [MeasurableSpace X] [MeasurableSpace V]

/-- Sum over the six ordered distinct vertex pairs of a chamber. -/
def pairs (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 1 + a 1 * b 0 + a 1 * b 2 + a 2 * b 1 + a 2 * b 0 + a 0 * b 2

def energy (a : Fin 3 → ℝ) : ℝ :=
  (a 0 - a 1)^2 + (a 1 - a 2)^2 + (a 2 - a 0)^2

def squares (a : Fin 3 → ℝ) : ℝ := (a 0)^2 + (a 1)^2 + (a 2)^2

theorem pairs_energy (a : Fin 3 → ℝ) : pairs a a = 2 * squares a - energy a := by
  unfold pairs squares energy
  ring

theorem energy_nonneg (a : Fin 3 → ℝ) : 0 ≤ energy a :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem energy_zero (a : Fin 3 → ℝ) (h : energy a = 0) (j : Fin 3) : a j = a 0 := by
  unfold energy at h
  have h₁ : (a 0 - a 1)^2 = 0 := by
    nlinarith only [h, sq_nonneg (a 1 - a 2),
      sq_nonneg (a 2 - a 0), sq_nonneg (a 0 - a 1)]
  have h₂ : (a 2 - a 0)^2 = 0 := by
    nlinarith only [h, sq_nonneg (a 1 - a 2),
      sq_nonneg (a 2 - a 0), sq_nonneg (a 0 - a 1)]
  fin_cases j
  · rfl
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h₁)).symm
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h₂)

/-- The only analytic identities in this incidence model specify the
marginal on vertices and the walk pairing on uniformly ordered edges. -/
structure Model (μ : Measure X) (ν : Measure V) (T : ι → X → X)
    (M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) where
  v : Fin 3 → X → V
  mv : ∀ i, Measurable (v i)
  law : ν + ν + ν = μ.map (v 0) + μ.map (v 1) + μ.map (v 2)
  preserve : ∀ i, MeasurePreserving (T i) μ μ
  retains : ∀ i, ∀ᵐ x ∂μ, ∃ j, v j (T i x) = v j x
  walk : ∀ f g : Lp ℝ 2 ν, 6 * ⟪f, M g⟫_ℝ =
    ∫ x, pairs (fun j => f (v j x)) (fun j => g (v j x)) ∂μ

namespace Model
variable {μ : Measure X} {ν : Measure V} {T : ι → X → X} {M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}
    (A : Model μ ν T M)

def atVertices (f : Lp ℝ 2 ν) (x : X) (j : Fin 3) := f (A.v j x)

include A

theorem symmetric (f g : Lp ℝ 2 ν) : ⟪M f, g⟫_ℝ = ⟪f, M g⟫_ℝ := by
  rw [real_inner_comm]
  apply mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0)
  rw [A.walk, A.walk]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  unfold pairs
  ring

/-- The vertex marginal controls the square integral on each of the
three coordinate maps, even though its individual marginal may differ. -/
theorem map_integrable (f : Lp ℝ 2 ν) (j : Fin 3) :
    Integrable (fun v => (f v)^2) (μ.map (A.v j)) := by
  have hi := (Lp.memLp f).integrable_sq
  have h : Integrable (fun v => (f v)^2) (ν+ν+ν) :=
    (hi.add_measure hi).add_measure hi
  rw [A.law, integrable_add_measure, integrable_add_measure] at h
  fin_cases j
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem vertex_memLp (f : Lp ℝ 2 ν) (j : Fin 3) :
    MemLp (fun x => A.atVertices f x j) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    ((Lp.stronglyMeasurable f).comp_measurable (A.mv j)).aestronglyMeasurable).mpr
  exact (A.map_integrable f j).comp_measurable (A.mv j)

theorem integrable_squares (f : Lp ℝ 2 ν) :
    Integrable (fun x => squares (A.atVertices f x)) μ := by
  have h := fun i => (A.vertex_memLp f i).integrable_sq
  exact ((h 0).add (h 1)).add (h 2)

theorem integrable_pairs (f g : Lp ℝ 2 ν) :
    Integrable (fun x => pairs (A.atVertices f x) (A.atVertices g x)) μ := by
  have h := fun i j => (A.vertex_memLp f i).integrable_mul (A.vertex_memLp g j)
  exact (((((h 0 1).add (h 1 0)).add (h 1 2)).add (h 2 1)).add (h 2 0)).add (h 0 2)

theorem integrable_energy (f : Lp ℝ 2 ν) :
    Integrable (fun x => energy (A.atVertices f x)) μ := by
  have h := fun i j => ((A.vertex_memLp f i).sub (A.vertex_memLp f j)).integrable_sq
  exact ((h 0 1).add (h 1 2)).add (h 2 0)

theorem integral_squares (f : Lp ℝ 2 ν) :
    (∫ x, squares (A.atVertices f x) ∂μ) = 3 * ‖f‖^2 := by
  have h := fun i => (A.vertex_memLp f i).integrable_sq
  have g := fun i => A.map_integrable f i
  have hν := (Lp.memLp f).integrable_sq
  have hf : (∫ v, (f v)^2 ∂ν) = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hmap (i : Fin 3) : (∫ x, (A.atVertices f x i)^2 ∂μ) =
      ∫ z, (f z)^2 ∂(μ.map (A.v i)) :=
    (integral_map (A.mv i).aemeasurable (g i).aestronglyMeasurable).symm
  unfold squares
  rw [integral_add ((h 0).add'' (h 1)) (h 2), integral_add (h 0) (h 1),
    hmap, hmap, hmap, ← integral_add_measure (g 0) (g 1),
    ← integral_add_measure ((g 0).add_measure (g 1)) (g 2), ← A.law,
    integral_add_measure (hν.add_measure hν) hν, integral_add_measure hν hν, hf]
  ring

/-- The Dirichlet identity for the ordered-pair walk. -/
theorem dirichlet (f : Lp ℝ 2 ν) :
    (∫ x, energy (A.atVertices f x) ∂μ) = 6 * (‖f‖^2 - ⟪f, M f⟫_ℝ) := by
  have h : 6 * ⟪f, M f⟫_ℝ = ∫ x, pairs (A.atVertices f x) (A.atVertices f x) ∂μ :=
    A.walk _ _
  simp_rw [pairs_energy] at h
  rw [integral_sub ((A.integrable_squares f).const_mul 2) (A.integrable_energy f),
    integral_const_mul, A.integral_squares] at h
  linarith

theorem bound (f : Lp ℝ 2 ν) : ⟪f, M f⟫_ℝ ≤ ‖f‖^2 := by
  have h : 0 ≤ ∫ x, energy (A.atVertices f x) ∂μ :=
    integral_nonneg fun _ => energy_nonneg _
  rw [A.dirichlet f] at h
  linarith

theorem constant_ae (f : Lp ℝ 2 ν) (h : M f = f) :
    ∀ᵐ x ∂μ, ∀ j, f (A.v j x) = f (A.v 0 x) := by
  have h0 := A.dirichlet f
  rw [h, real_inner_self_eq_norm_sq, sub_self, mul_zero] at h0
  have ho := (integral_eq_zero_iff_of_nonneg
    (fun _ => energy_nonneg _) (A.integrable_energy f)).mp h0
  filter_upwards [ho] with x hx
  exact energy_zero (A.atVertices f x) hx


variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A fixed function gives the same level-set mass in both spaces.
The transfer works for arbitrary measurable subsets of the scalar line. -/
theorem transfer_set (f : Lp ℝ 2 ν) (h : M f = f)
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∃ s, MeasurableSet s ∧ ChamberMass.Invariant μ T s ∧ μ s = ν {z | f z ∈ B} := by
  let b := {z | f z ∈ B}
  have hb : MeasurableSet b := hB.preimage (Lp.stronglyMeasurable f).measurable
  let s := A.v 0 ⁻¹' b
  have ho := A.constant_ae f h
  refine ⟨s, hb.preimage (A.mv 0), ?_, ?_⟩
  · intro i
    filter_upwards [ho, (A.preserve i).quasiMeasurePreserving.ae ho,
      A.retains i] with x hx ht hr
    obtain ⟨j,hj⟩ := hr
    change f (A.v 0 (T i x)) ∈ B ↔ f (A.v 0 x) ∈ B
    rw [← ht j, ← hx j, hj]
  · have hs (j : Fin 3) : (μ.map (A.v j)) b = μ s := by
      rw [Measure.map_apply (A.mv j) hb]
      apply measure_congr
      filter_upwards [ho] with x hx
      change (f (A.v j x) ∈ B) = (f (A.v 0 x) ∈ B)
      rw [hx j]
    have he := congrArg (fun ρ : Measure V => ρ b) A.law
    simp only [Measure.add_apply, hs] at he
    have hr := congrArg ENNReal.toReal he
    have hν := measure_ne_top ν b
    have hμ := measure_ne_top μ s
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hν,hν⟩) hν,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hμ,hμ⟩) hμ,
      ENNReal.toReal_add hν hν, ENNReal.toReal_add hμ hμ] at hr
    apply (ENNReal.toReal_eq_toReal hμ hν).mp
    linarith

theorem transfer (y : Lp ℝ 2 ν) (hy : M y = y) (t : ℝ) :
    ∃ s, MeasurableSet s ∧ ChamberMass.Invariant μ T s ∧ μ s = ν {z | t < (y z)^2} :=
  A.transfer_set y hy {a : ℝ | t < a^2}
    (measurableSet_lt measurable_const (measurable_id.pow_const _))

end Model
end LinearTest.ChamberIncidence
