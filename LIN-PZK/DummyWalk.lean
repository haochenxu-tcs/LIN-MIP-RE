import Advance.PacketProfile

/-!
## Internal control words only

The ground letters are the left summand of the controls. The deployed
network still contains every external edge, but none of the following
weighted comparisons use color stationarity of those edges.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace LinearTest.Hon.FiniteImage.Scheme
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span
open Expand.Stage
open Pruning.Corners.ChamberSlots (avg_ind)

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (S : ∀ i, ((concrete k p σ P C).pad B i).Points p) (η : ℝ)

def ColorStationaryInternal :=
  ∀ z : Ground r, Tendsto (fun i => density {x |
    field σ P C B S i (onControls σ P C B S i (.inl z) x) ≠ field σ P C B S i x}) atTop (𝓝 0)

theorem colorCost_meanInternal (hcol : ColorStationaryInternal σ P C B S) (w : W (Ground r)) :
    Tendsto (fun i => 𝔼 x, colorCost σ P C B S (Test.rename Sum.inl w) i x) atTop (𝓝 0) := by
  have h := Path.color_stable (field σ P C B S)
    (fun i => onControls σ P C B S i ∘ Sum.inl) hcol w
  refine h.congr' (Eventually.of_forall fun i => ?_)
  unfold colorCost Path.execute
  simp only [Test.rename_eval]
  exact (avg_ind _).symm

section
variable {σ P C B S η}
def TracksColorsInternal (M : Scheme σ P C B S η) :=
  ∀ w : W (Ground r), M.T.Tracks (colorCost σ P C B S (Test.rename Sum.inl w))
end

theorem deploy_colorsInternal (hd : Deployed σ P C B S η)
    (hcol : ColorStationaryInternal σ P C B S) :
    ∃ M : Scheme σ P C B S η, M.TracksColorsInternal :=
  hd (fun w : W (Ground r) => colorCost σ P C B S (Test.rename Sum.inl w))
    (fun _ _ _ => (Repair.ind_mem _).1) (colorCost_meanInternal σ P C B S hcol)

variable {σ P C B S η} (M : Scheme σ P C B S η)

abbrev internalActs (n : ℕ) : Ground r → Perm (Pt (S (M.φ n)).dim) := M.acts n ∘ Sum.inl

theorem edgeInternal (hcol : ColorStationaryInternal σ P C B S) :
    Cut.EdgeLimit M.stage M.hue M.level M.deg M.internalActs M.radius M.action atTop := by
  have hp := cutoff_pos (survey_distance σ P C B S M.T M.surv)
  have hm := M.N.matching
  have hφ := M.strict.tendsto_atTop
  refine Cut.edge_limit _ _ _ _ _ _ _ hp (hm.vanishes.comp hφ)
    (Eventually.of_forall fun n => ⟨(M.D n).total,(M.aligned n).1,(hm.positive _).le⟩)
    ?_ ?_ ?_ (fun z => (hcol z).comp hφ)
  · intro z
    filter_upwards [hφ.eventually (preserves_rank σ P C B S M.T (η:=η) M.N M.reg (.inl z))]
      with n hn
    exact hn _ (M.D n) (M.aligned n)
  · intro z
    filter_upwards [hφ.eventually hm.edges] with n hn j x y hd
    exact Cut.moves_apply _ _ _ _ _ _ _ hn.1 hd
  · intro z
    refine squeeze_zero' (Eventually.of_forall fun _ => density_nonneg _) ?_ (hm.vanishes.comp hφ)
    filter_upwards [hφ.eventually hm.edges] with n hn
    exact hn.2 (.inl z)

theorem walkInternal (hcol : ColorStationaryInternal σ P C B S) (w : W (Ground r)) :
    Tendsto (fun n => Cut.walkCost (M.stage n) (M.hue n) M.level (M.deg n)
      (M.acts n) (M.radius n) (M.moves n) (Test.rename Sum.inl w)) atTop (𝓝 0) := by
  induction w with
  | nil => simp only [Test.rename,List.map_nil,Cut.walkCost_nil]; exact tendsto_const_nhds
  | cons z w ih =>
    have hb := ih.add (M.edgeInternal hcol z.1)
    rw [add_zero] at hb
    exact squeeze_zero (fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (Regroup.weight_nonneg ..) (density_nonneg _))
      (fun n => Cut.walkCost_cons (M.stage n) (M.hue n) M.level (M.deg n)
        (M.acts n) (M.radius n) (M.moves n) (.inl z.1,z.2) (Test.rename Sum.inl w)) hb

theorem compareInternal (hcol : ColorStationaryInternal σ P C B S) {v w : W (Ground r)}
    (he : Tower.EqualAtLimit atTop (onControls σ P C B S)
      (Test.rename Sum.inl v) (Test.rename Sum.inl w)) :
    Tendsto (fun n => ∑ j, (M.D n).wgt j * Hamming.d
      (word (orient (M.moves n j)) (Test.rename Sum.inl v))
      (word (orient (M.moves n j)) (Test.rename Sum.inl w))) atTop (𝓝 0) := by
  have hb := (M.walkInternal hcol v).add (M.walkInternal hcol w)
  rw [add_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (Regroup.weight_nonneg ..) (density_nonneg _)) ?_ hb
  filter_upwards [M.strict.tendsto_atTop.eventually (M.N.all_endpoints he)] with n hn
  exact Cut.compare_words _ _ _ _ _ _ _ _ _ hn

theorem trace_limitInternal (hcol : ColorStationaryInternal σ P C B S) (w : W (Ground r)) :
    Tendsto (fun n => ∑ j, (M.D n).wgt j * density {x | ¬ M.follows n j w x}) atTop (𝓝 0) := by
  change Tendsto (fun n => Cut.traceCost (M.stage n) (M.hue n) M.level (M.deg n)
      (M.acts n) (M.radius n) (M.moves n) Sum.inl w) atTop (𝓝 0)
  induction w with
  | nil => simp only [Cut.traceCost_nil]; exact tendsto_const_nhds
  | cons z w ih =>
    have hb := (M.edgeInternal hcol z.1).add ih
    rw [add_zero] at hb
    exact squeeze_zero (fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (Regroup.weight_nonneg ..) (density_nonneg _))
      (fun n => Cut.traceCost_cons (M.stage n) (M.hue n) M.level (M.deg n)
        (M.acts n) (M.radius n) (M.moves n) Sum.inl z w) hb

theorem law_limitInternal (hcol : ColorStationaryInternal σ P C B S) (w : BitGame.ExternalPorts.Law (ground r))
    (he : Tower.Returns atTop (onControls σ P C B S) (Test.rename Sum.inl w.val)) :
    Tendsto (fun n => ∑ j, (M.D n).wgt j *
      density {x | Framing.broken (M.action n j) (M.transport n j) w.val x}) atTop (𝓝 0) := by
  have h₁ := M.trace_limitInternal hcol w.val
  have h₂ := M.compareInternal hcol (v := w.val) (w := []) he
  have hl := h₁.add h₂
  rw [add_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hl
  · exact sum_nonneg fun j _ => mul_nonneg (Regroup.weight_nonneg ..) (density_nonneg _)
  filter_upwards [M.strict.tendsto_atTop.eventually
    (M.N.broken_bound Sum.inl w.val he)] with n hn
  exact hn (M.hue n) M.level (M.deg n) (M.moves n) (M.basis n)

end LinearTest.Hon.FiniteImage.Scheme
