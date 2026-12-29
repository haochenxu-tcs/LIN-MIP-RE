import Advance.UnitRound
import Advance.LineUnits
import Advance.BlockFinal

/-! The relative commutant of the given Kazhdan presentation is realized
by actual finite star subalgebras on the same matrix domains. -/
noncomputable section
namespace LinearTest.Internal
open Filter Matrix Improvement Center
open scoped Matrix Topology
variable {J : Type} [Fintype J] [Nonempty J]
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ}
    {P : Equations J}

theorem Solves.reconstruct (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hg : RelativeT.Property (Presented P) ⊤) :
    ∃ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ),
      (∀ i, starClosed (C i)) ∧ First (U : Filter ℕ) C u := by
  obtain ⟨_,b,v,ρ,_,_,_,_,_,_,_,_,hr,_,ht,hl,hrd⟩ := solved_lines h hu hg
  have hc : ∀ᶠ i in (U : Filter ℕ),
      ∃ C : Subalgebra ℂ (Matrix (X i) (X i) ℂ), starClosed C ∧
        ∀ A, OpBound A 1 → delta (matrixExpectation C A)
          ((lazyMatrix (fun j => v j i) ^ b i) A) ≤ unitLoss (ρ i) := by
    filter_upwards [hl,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/1024)]
      with i hi hs
    obtain ⟨I,hI,E,t,R,W,he,ho,htot,hloss,hunits⟩ :=
      rectangular_units (fun j => v j i) (b i) hi (hr i) hs
    exact unit_coordinate _ _ he ho htot hloss hunits
  obtain ⟨C,hC,hround⟩ := select_rounding (v:=v) (b:=b) (unitLoss_limit ht) hc
  exact ⟨C,hC,(hrd C hC).mpr hround⟩

theorem Solves.frame_represents (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hg : RelativeT.Property (Presented P) ⊤) :
    ∃ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ),
      (∀ i, starClosed (C i)) ∧ Frame.Represents (U : Filter ℕ) C u := by
  obtain ⟨C,hC,hf⟩ := h.reconstruct hu hg
  exact ⟨C,hC,hf.represents hC⟩

theorem Solves.uniform_rounding (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hg : RelativeT.Property (Presented P) ⊤) :
    ∃ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ), (∀ i, starClosed (C i)) ∧
      ∀ L : ℕ → ℕ, Tendsto L (U : Filter ℕ) atTop →
      ∃ b : ℕ → ℕ, Tendsto b (U : Filter ℕ) atTop ∧
        (∀ i, b i ≤ L i) ∧ Rounds U u b C := by
  obtain ⟨C,hC,hf⟩ := h.reconstruct hu hg
  obtain ⟨K,hK,hR⟩ := h.rounding_iff hu hg
  refine ⟨C,hC,fun L hL => ?_⟩
  let b := fun i => min (L i) (K i)
  have hb : Tendsto b (U : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [hK.eventually (eventually_ge_atTop m),
      hL.eventually (eventually_ge_atTop m)] with i hk hl
    exact le_min hl hk
  have hle : ∀ᶠ i in (U : Filter ℕ), b i ≤ K i :=
    Eventually.of_forall fun i => min_le_right _ _
  exact ⟨b,hb,fun _ => min_le_left _ _,(hR b hb hle C hC).mp hf⟩

end LinearTest.Internal
