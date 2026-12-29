import LinearTest.StarTerminal
import LinearTest.StarLink
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.FunProp

/-! # Uniform H1 error from measured incidence limits

Only three scalar moments of a bounded sequence of vertex tests have
to be represented in a measured incidence model. The mass floor and
local link estimate then imply H1 for that model. Maximizing the defect
on each finite cube makes this estimate uniform in the entire sequence
of pruning prefixes.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair Filter MeasureTheory ChamberIncidence LinkAveraging
open scoped BigOperators Classical Topology InnerProductSpace

section Finite
variable {F V E : Type} [Fintype F] [Fintype V] (G : Corners F V E)

def defect (q l : ℝ) (f : V → ℝ) := G.pair f f - (q * (G.mean f)^2 + l * G.second f)

omit [Fintype V] in
theorem extremizer (q l : ℝ) :
    ∃ f : V → ℝ, (∀ x, f x ∈ Set.Icc (0:ℝ) 2) ∧ 0 ≤ G.defect q l f ∧
      G.ApproxH1 q l (G.defect q l f) := by
  have hc : Continuous (G.defect q l) := by
    unfold defect second mean pair
    simp only [Fintype.expect_eq_sum_div_card]
    fun_prop
  have h₀ : (0 : V → ℝ) ∈ Set.Icc 0 (fun _ => (2:ℝ)) :=
    ⟨le_rfl,fun x => by norm_num⟩
  obtain ⟨f,hf,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hc.continuousOn
  refine ⟨f,fun x => ⟨hf.1 x,hf.2 x⟩,?_,?_⟩
  · have hz : G.defect q l 0 = 0 := by simp [defect,second,mean,pair]
    exact hz ▸ (show G.defect q l 0 ≤ G.defect q l f from hmax h₀)
  intro g hg
  have h : G.defect q l g ≤ G.defect q l f := hmax ⟨fun x => (hg x).1,fun x => (hg x).2⟩
  exact sub_le_iff_le_add'.mp h

end Finite

variable {F V E : ℕ → Type} [∀ n, Fintype (F n)] [∀ n, Fintype (V n)]
    (G : ∀ n, Corners (F n) (V n) (E n)) {q : ℕ} {γ : ℝ}

/-- Interface for the remaining construction of the measured ultralimit.
No global walk inequality occurs among these fields. -/
structure MomentModel (U : Ultrafilter ℕ) (q : ℕ) (γ : ℝ) where
  X : Type
  Y : Type
  I : Type
  [mx : MeasurableSpace X]
  [my : MeasurableSpace Y]
  μ : Measure X
  ν : Measure Y
  [pμ : IsProbabilityMeasure μ]
  [pν : IsProbabilityMeasure ν]
  T : I → X → X
  M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν
  A : Model μ ν T M
  L : Y → Link Y
  laws : Disintegration A L
  local_coordinates : ∀ᵐ y ∂ν, (L y).Mixed γ
  floor : ChamberMass.MassFloor μ T q
  tests : ∀ f : ∀ n, V n → ℝ, (∀ n x, f n x ∈ Set.Icc (0:ℝ) 2) →
    ∃ z : Lp ℝ 2 ν, (∀ᵐ y ∂ν, 0 ≤ z y) ∧
      Tendsto (fun n => (G n).mean (f n)) (U : Filter ℕ) (𝓝 (∫ y, z y ∂ν)) ∧
      Tendsto (fun n => (G n).second (f n)) (U : Filter ℕ) (𝓝 (‖z‖^2)) ∧
      Tendsto (fun n => (G n).pair (f n) (f n)) (U : Filter ℕ) (𝓝 ⟪z, M z⟫_ℝ)

omit [∀ n, Fintype (V n)] in
theorem uniform_h1 (hq : 0 < q) (hg : 0 < γ) (hg' : γ < 1/2)
    (hm : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Nonempty (MomentModel G U q γ)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, (G n).ApproxH1 q (γ/(1-γ)) (ε n) := by
  choose f hf hn hw using fun n => (G n).extremizer q (γ/(1-γ))
  refine ⟨_,hn,?_,hw⟩
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  obtain ⟨m⟩ := hm U hu
  letI := m.mx
  letI := m.my
  letI := m.pμ
  letI := m.pν
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := m.tests f hf
  have h := LinkAveraging.h1 hq m.floor m.laws hg.le hg'
    (m.local_coordinates.mono (fun _ h => h.upper hg)) z hz
  have ht := h₃.sub (((h₁.pow 2).const_mul (q:ℝ)).add (h₂.const_mul (γ/(1-γ))))
  have he := le_antisymm (sub_nonpos.mpr h) (ge_of_tendsto ht (Eventually.of_forall hn))
  rw [he] at ht
  exact ht

end LinearTest.Pruning.Corners
