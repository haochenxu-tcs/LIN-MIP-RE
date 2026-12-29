import DummyPoints
import DummyAddressBound
import DummyWalk
import IndexedDirect

/-!
# From a readout to the subsequence of arithmetic instances

The scheme depends on the structural readout. The same scheme and the
same set of labels are used throughout each geometry, independently of
the sampled arithmetic query. Loss on the original arithmetic sampler
remains small along its strictly increasing subsequence.
-/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Generate Draw Filter
open scoped Classical Topology
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span

variable {p : ℕ} [Fact p.Prime] (w : ℕ → Instance)
    (R : Hon.Relators 8 J (H 8 p J)) (C : Hon.Lift.Laws (directionMap 8 p J))
    {ℓ : ℕ} {δ η : ℝ}
    {Q : Plan.Presentation.MatrixData ((concrete 0 p shapes R C).pad (book w)) p}
    {S : ∀ i, ((concrete 0 p shapes R C).pad (book w) i).Points p}
    {d : ℕ → ℝ}

theorem labeled_scheme
    (hs : ((concrete 0 p shapes R C).presentation (book w) ℓ).Readout Q atTop S d)
    (hphi : phiC 8 p J ⊆ C) (hp : Repair.Flags.Sufficient (exponent 8 J) p δ η)
    (hcol : Scheme.ColorStationaryInternal shapes R C (book w) S) :
    ∃ M : Scheme shapes R C (book w) S η, M.TracksColorsInternal ∧
      ∃ L : DummyAddress.Labels M, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n b, DummyAddress.fee M L n b ≤ e n := by
  have hdep : Deployed shapes R C (book w) S η := deploy shapes R C (book w) S η hs hphi hp
  obtain ⟨M,hc⟩ := Scheme.deploy_colorsInternal shapes R C (book w) S η hdep hcol
  exact ⟨M,hc,DummyAddress.addresses M hs⟩

theorem halt_along (M : Scheme shapes R C (book w) S η)
    (h₂ : (2 : ZMod p) ≠ 0)
    (he : Tendsto (fun i => (pts (w i) (concrete 0 p shapes R C) (S i)).loss (coins (w i)))
      atTop (𝓝 0))
    (G : ∀ i, IndexedTape.Plan.Geometry
      (pts (w (M.φ i)) (concrete 0 p shapes R C) (S (M.φ i))))
    (h : IndexedTape.Plan.FiniteDirectFits (K := fun _ => Key)
      (F := fun i => Group (w (M.φ i))) (n := width)
      (fun i => plan (w (M.φ i)))
      (fun i => pts (w (M.φ i)) (concrete 0 p shapes R C) (S (M.φ i)))
      G (min (distance 8 p J η) 1) 2304 atTop) :
    ∀ᶠ i in atTop, Halt (w (M.φ i)).E :=
  finite_halt (fun i => w (M.φ i))
    (fun i => pts (w (M.φ i)) (concrete 0 p shapes R C) (S (M.φ i)))
    G le_rfl h₂ M.dist_pos (min_le_right _ _) (by norm_num)
    (he.comp M.strict.tendsto_atTop) h

end PZK.Input.Index.Dummy
