import LinearTest.ExpanderMass
import LinearTest.LinkAveraging

/-!
# The spectral estimate on the completed counting ultralimit (P §4.2)

The mass floor is derived from the original finite expander inequality.
The fixed auxiliary coordinate can move by any skew permutation. The
hypotheses on the limit geometry are the incidence formulae and the
centered local link estimate, with no bound on the global walk assumed.
-/
noncomputable section
namespace LinearTest.LoebH1
open Filter MeasureTheory ExpanderMass ChamberIncidence LinkAveraging
open scoped Topology InnerProductSpace

variable {Y Z : ℕ → Type*} [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    {Q I : Type*} [Fintype Q] [Nonempty Q] [Fintype I]
    (U : Ultrafilter ℕ) [m : MeasurableSpace (∀ n, Z n)]
    (hm : m = MeasurableSpace.generateFrom (Set.range (internal U)))
    (hu : (U : Filter ℕ) ≤ atTop)
    (e : ∀ n, Y n × Q ↪ Z n)
    (hpad : Tendsto (fun n => density (Set.range (e n))ᶜ) (U : Filter ℕ) (𝓝 0))
    (σ : ∀ n, I → Equiv.Perm (Y n)) (T : ∀ n, I → Equiv.Perm (Z n))
    {c : ℝ} (hc : 0 < c) (hexp : ∀ n, Expands (σ n) c)
    (τ : ∀ n, I → Y n → Equiv.Perm Q)
    (hed : ∀ i, Tendsto (fun n => density
      {p : Y n × Q | T n i (e n p) ≠ e n (σ n i p.1, τ n i p.1 p.2)}) (U : Filter ℕ) (𝓝 0))
    {V : Type*} [MeasurableSpace V] {ν : Measure V} [IsProbabilityMeasure ν]
    {M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}

include hpad hc hexp hed in
/-- H1 for the padded construction. Each individual generator has
vanishing edit density. The chamber measure and its invariant masses are
derived from the unweighted finite models. -/
theorem padded_h1
    {A : Model (countLimit U hm hu).completion (T := fun i => liftMap (fun n => T n i)) ν M}
    {L : V → Link V} {γ : ℝ} (h : Disintegration A L) (hγ0 : 0 ≤ γ) (hγ : γ < 1/2)
    (hg : ∀ᵐ v ∂ν, (L v).Upper γ) (f : Lp ℝ 2 ν) (hf : ∀ᵐ v ∂ν, 0 ≤ f v) :
    ⟪f, M f⟫_ℝ ≤ Fintype.card Q * (∫ v, f v ∂ν)^2 + γ / (1 - γ) * ‖f‖^2 := by
  haveI : IsProbabilityMeasure (countLimit U hm hu).completion :=
    ⟨(countLimit_prob U hm hu).measure_univ⟩
  exact LinkAveraging.h1 Fintype.card_pos
    (padded_floor U hm hu e hpad σ T hc hexp τ hed) h hγ0 hγ hg f hf

end LinearTest.LoebH1
