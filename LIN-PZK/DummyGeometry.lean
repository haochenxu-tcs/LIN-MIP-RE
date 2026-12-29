import DummyRank
import DummyCut

/-! # The geometric hypotheses for the full indexed input test -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Generate Draw Test BitGame ChartsRecovery Table8 Finset Filter
open scoped Classical Topology BigOperators
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span

variable {p : ℕ} [Fact p.Prime] (w : ℕ → Instance)
    (R : Hon.Relators 8 J (H 8 p J)) (C : Hon.Lift.Laws (directionMap 8 p J))
    {S : ∀ i, ((concrete 0 p shapes R C).pad (book w) i).Points p}
    {η : ℝ} (M : Scheme shapes R C (book w) S η) (L : DummyAddress.Labels M)
    {ℓ : ℕ} {Q : Draw.Plan.Presentation.MatrixData ((concrete 0 p shapes R C).pad (book w)) p}
    {d : ℕ → ℝ} (hs : ((concrete 0 p shapes R C).presentation (book w) ℓ).Readout Q atTop S d)
    (hi : Center.groundList layout ⊆ R.chart)
    (hcol : Scheme.ColorStationaryInternal shapes R C (book w) S)
    (hc : M.TracksColorsInternal) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hfee : ∀ n b, DummyAddress.fee M L n b ≤ e n)

include hs hcol

include hi in
theorem laws_limit (v : ExternalPorts.Law (ground 8)) (hv : v ∈ Center.groundTests layout) :
    Tendsto (fun n => (finished w R C M L n).relationError v) atTop (𝓝 0) := by
  simp only [finished,IndexedTape.Plan.Geometry.exact_laws]
  exact M.law_limitInternal hcol v
    (ground_returns_full shapes R C (book w) ℓ hs layout hi v hv)

include hc he hfee

theorem cut_limit :
    Tendsto (fun n => (finished w R C M L n).cutError) atTop (𝓝 0) := by
  obtain ⟨a,ha,hgap⟩ := DummyAddress.cuts M L hcol
    (DummyAddress.guard_of_readout M ℓ hs) he hfee
  have h (n : ℕ) := (rank w R C M L n).cut_bounds (M.transport n)
    (rank_valid w R C M L n) (abs_nonneg (a n)) (fun b t =>
      (hgap n (b.1,some b.2) t).trans (le_abs_self _))
  refine squeeze_zero (fun n => (h n).1) (fun n => (h n).2) ?_
  simpa only [abs_zero,mul_zero,add_zero] using
    ((profiles_limit w R C M L hcol hc).add
      (ha.abs.const_mul (Fintype.card (Ground 8):ℝ))).const_mul ((Index.width * 101 : ℕ) : ℝ)

include hi in
theorem fits :
    IndexedTape.Plan.FiniteDirectFits
      (K := fun _ => Index.Key) (F := fun i => Group (w (M.φ i))) (n := Index.width)
      (H := fun _ => Hon.Aux 8 J (H 8 p J)) (p := p)
      (fun i => plan (w (M.φ i)))
      (fun i => pts (w (M.φ i)) (concrete 0 p shapes R C) (S (M.φ i)))
      (finished w R C M L) (min (distance 8 p J η) 1) 2304 atTop :=
  ⟨finished_valid w R C M L,repair_limit w R C M L,access_limit w R C M L hcol he hfee,
   paths_limit w R C M L hcol hc,cut_limit w R C M L hs hcol hc he hfee,
   laws_limit w R C M L hs hi hcol⟩

end PZK.Input.Index.Dummy
