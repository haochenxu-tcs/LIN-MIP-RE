import LinearTest.ChamberH1
import LinearTest.ChamberIncidence
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Link averages in the measured triangular complex (P §4, H1)

A dart is an oriented edge of a vertex link, with multiplicities.
Reversing the dart exchanges its two ends. The centered estimate is on
functions of the endpoint, allowing a bipartite link with eigenvalue -1.
No lower spectral bound is used.
-/
noncomputable section
namespace LinearTest.LinkAveraging
open MeasureTheory Filter Finset ChamberIncidence
open scoped BigOperators InnerProductSpace

variable {V X ι : Type*}

structure Link (V : Type*) where
  n : ℕ
  pos : 0 < n
  rev : Equiv.Perm (Fin n)
  invol : ∀ i, rev (rev i) = i
  node : Fin n → V

namespace Link
variable (L : Link V)

def mean (f : V → ℝ) := 𝔼 i, f (L.node i)
def moment (f : V → ℝ) := 𝔼 i, (f (L.node i))^2
def pair (f : V → ℝ) := 𝔼 i, f (L.node i) * f (L.node (L.rev i))

def Upper (γ : ℝ) : Prop := ∀ f : V → ℝ, L.mean f = 0 → L.pair f ≤ γ * L.moment f

theorem center {γ : ℝ} (h : L.Upper γ) (f : V → ℝ) :
    L.pair f ≤ γ * L.moment f + (1-γ) * (L.mean f)^2 := by
  haveI : NeZero L.n := ⟨L.pos.ne'⟩
  let a := L.mean f
  let z := fun v => f v - a
  have hz : L.mean z = 0 := by
    unfold mean z
    rw [expect_sub_distrib, Fintype.expect_const]
    exact sub_self _
  have he : (𝔼 i, f (L.node (L.rev i))) = a :=
    Fintype.expect_equiv L.rev _ _ (fun _ => rfl)
  have hf : (𝔼 i, f (L.node i)) = a := rfl
  have eqp : L.pair z = L.pair f - a^2 := by
    unfold pair z
    simp only [sub_mul, mul_sub, expect_sub_distrib, ← expect_mul, ← mul_expect,
      Fintype.expect_const, he, hf]
    ring
  have eqm : L.moment z = L.moment f - a^2 := by
    unfold moment z
    simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
      ← mul_expect, Fintype.expect_const, hf]
    ring
  have hh := h z hz
  rw [eqp, eqm] at hh
  change L.pair f ≤ γ * L.moment f + (1-γ)*a^2
  linarith only [hh]
end Link

variable [MeasurableSpace V] [MeasurableSpace X] {μ : Measure X} {ν : Measure V}
  {T : ι → X → X} {M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}

/-- The conditional link laws of uniform incidence. The square marginal
uses each of the three vertices once. The pair marginal uses each ordered
edge once. Integrability is explicit for both conditional sums. -/
structure Disintegration (A : Model μ ν T M) (L : V → Link V) : Prop where
  walk_mean : ∀ f : Lp ℝ 2 ν, ∀ᵐ v ∂ν, (L v).mean f = M f v
  im : ∀ f : Lp ℝ 2 ν, Integrable (fun v => (L v).moment f) ν
  ip : ∀ f : Lp ℝ 2 ν, Integrable (fun v => (L v).pair f) ν
  vertices : ∀ f : Lp ℝ 2 ν, 3 * (∫ v, (L v).moment f ∂ν) =
    ∫ x, squares (A.atVertices f x) ∂μ
  edges : ∀ f : Lp ℝ 2 ν, 6 * (∫ v, (L v).pair f ∂ν) =
    ∫ x, pairs (A.atVertices f x) (A.atVertices f x) ∂μ

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pre_gap {A : Model μ ν T M} {L : V → Link V} {γ : ℝ}
    (h : Disintegration A L) (hg : ∀ᵐ v ∂ν, (L v).Upper γ)
    (f : Lp ℝ 2 ν) :
    ⟪f, M f⟫_ℝ ≤ γ * ‖f‖^2 + (1-γ)*‖M f‖^2 := by
  have he : ⟪f, M f⟫_ℝ = ∫ v, (L v).pair f ∂ν :=
    mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0) ((A.walk f f).trans (h.edges f).symm)
  have hv : (∫ v, (L v).moment f ∂ν) = ‖f‖^2 :=
    mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) ((h.vertices f).trans (A.integral_squares f))
  have hi := (Lp.memLp (M f)).integrable_sq
  rw [he, ← hv, ← ChamberH1.norm_identity (M f), ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((h.im f).const_mul γ) (hi.const_mul (1-γ))]
  apply integral_mono_ae (h.ip f) (((h.im f).const_mul γ).add (hi.const_mul (1-γ)))
  filter_upwards [h.walk_mean f, hg] with v hm hgv
  simpa only [hm] using (L v).center hgv f

/-- (H1) with the second hypothesis of P 4.2 stated directly as the
mass floor. No eigenvalue conclusion about the global walk is assumed. -/
theorem h1 {q : ℕ} (hq : 0 < q) (hm : ChamberMass.MassFloor μ T q)
    {A : Model μ ν T M} {L : V → Link V} {γ : ℝ}
    (h : Disintegration A L) (hγ0 : 0 ≤ γ) (hγ : γ < 1/2)
    (hg : ∀ᵐ v ∂ν, (L v).Upper γ) (f : Lp ℝ 2 ν) (hf : ∀ᵐ v ∂ν, 0 ≤ f v) :
    ⟪f, M f⟫_ℝ ≤ q * (∫ v, f v ∂ν)^2 + γ / (1 - γ) * ‖f‖^2 :=
  ChamberH1.of_mass hq hm M A.symmetric A.bound hγ0 hγ (pre_gap h hg) A.transfer f hf

/-- The actual auxiliary product with the finite quotient Q on page 16.
The moves may have been changed on null sets. -/
theorem product_h1 {Q : Type*} [Fintype Q] [Group Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (hbase : ChamberMass.ErgodicBase μ T) (a : ι → Q)
    {U : ι → X × Q → X × Q}
    (hedit : ∀ i, (fun z : X × Q => (T i z.1, a i * z.2)) =ᵐ[μ.prod (ChamberMass.uniform Q)] U i)
    {A : Model (μ.prod (ChamberMass.uniform Q)) ν U M} {L : V → Link V} {γ : ℝ}
    (h : Disintegration A L) (hγ0 : 0 ≤ γ) (hγ : γ < 1/2)
    (hg : ∀ᵐ v ∂ν, (L v).Upper γ) (f : Lp ℝ 2 ν) (hf : ∀ᵐ v ∂ν, 0 ≤ f v) :
    ⟪f, M f⟫_ℝ ≤ Fintype.card Q * (∫ v, f v ∂ν)^2 + γ / (1-γ) * ‖f‖^2 :=
  h1 Fintype.card_pos ((ChamberMass.massFloor_congr hedit _).mp
    (ChamberMass.diagonal_extension hbase a)) h hγ0 hγ hg f hf

end LinearTest.LinkAveraging
