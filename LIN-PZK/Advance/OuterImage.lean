import Advance.OuterNormal

/-! Consequences preserved by every realization of the fixed presentation,
including the Hamming limit and the honest crossed-product realization. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw
open scoped Classical
variable {r p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {G : Type} [Group G]
    (f : Joint r p J →* G)

def rootImage := (f.comp (jointPhi r p J)).range

theorem rootImageT : RelativeT.Property (rootImage f) ⊤ :=
  Levi.quotient_property (phiT r p J) (f.comp (jointPhi r p J)).rangeRestrict
    (f.comp (jointPhi r p J)).rangeRestrict_surjective

theorem rootImage_eq : rootImage f =
    Subgroup.closure (Set.range (fun z : Source r p J => f (jointGen r p J (rootOf z)))) := by
  unfold rootImage
  rw [← OuterKit.range_generated _ _ (PresentedGroup.closure_range_of _)]
  simp only [MonoidHom.comp_apply,jointPhi_of]

theorem image_normalized : f.range ≤ (rootImage f).normalizer := by
  unfold rootImage
  rw [← MonoidHom.map_range]
  have hh : (jointPhi r p J).range.normalizer = ⊤ :=
    Subgroup.normalizer_eq_top_iff.mpr (jointNormal r p J)
  have h := Subgroup.le_normalizer_map (H:=(jointPhi r p J).range) f
  rwa [hh,← MonoidHom.range_eq_map] at h

theorem image_in (x : Symbols r p J) : f (jointGen r p J x) ∈ (rootImage f).normalizer :=
  image_normalized f ⟨_,rfl⟩

def imageAction : ChartCover r →* MulAut (rootImage f) :=
  (rootImage f).normalizerMonoidHom.comp
    ((f.comp (jointChart r p J)).codRestrict _ (fun _ => image_normalized f ⟨_,rfl⟩))

theorem imageAction_eval (x : Controls r) (a : rootImage f) :
    (imageAction f (PresentedGroup.of x) a).val =
      f (jointGen r p J (chartLabel x)) * a.val * (f (jointGen r p J (chartLabel x)))⁻¹ := by
  rw [← jointChart_of]
  rfl

theorem imageBitIn (j : J) : f (jointGen r p J (bitLabel r p j)) ∈ rootImage f := by
  obtain ⟨u,hu⟩ := jointBitIn r p J j
  exact ⟨u,congrArg f hu⟩

theorem imageBitCentral (j : J) {a : G} (ha : a ∈ rootImage f) :
    Commute (f (jointGen r p J (bitLabel r p j))) a := by
  obtain ⟨u,rfl⟩ := ha
  exact (jointBitCentral r p J j (a:=jointPhi r p J u) ⟨u,rfl⟩).map f

theorem imageBitSquare (j : J) :
    f (jointGen r p J (bitLabel r p j)) * f (jointGen r p J (bitLabel r p j)) = 1 := by
  rw [← map_mul,jointBitSquare,map_one]

end LinearTest.Hon.Generate
