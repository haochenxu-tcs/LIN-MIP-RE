import LinearTest.SmoothTagGen
import LinearTest.ChartRelations
import LinearTest.BitGame
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # A universal group for the phase-tag roster

The outer letters first live in a free group. Any one assignment of the
outer letters, over any instance, induces a homomorphism on the entire
integral phase tag. Thus one fixed list of conjugation words works for all
the finite models, even when their dimensions and periods vary.
-/
noncomputable section
namespace LinearTest.Hon
open Tag Levi.TagPart Test SemidirectProduct Words BitGame
open scoped Classical

variable {G F I : Type} [Group G] [Group F]

def ring (π : G →* F) : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ F :=
  (MonoidAlgebra.lift ℤ G _ ((MonoidAlgebra.of ℤ F).comp π)).toRingHom

theorem letter (π : G →* F) (g : G) :
    ring π (MonoidAlgebra.of ℤ G g) = MonoidAlgebra.of ℤ F (π g) :=
  MonoidAlgebra.lift_of ((MonoidAlgebra.of ℤ F).comp π) g

def push (π : G →* F) : Integral G Three →* Integral F Three :=
  SemidirectProduct.map (Block.changeRing (ring π)) π (fun g => by
    ext1 t
    change Block.changeRing (ring π) (Block.scale (MonoidAlgebra.of ℤ G g⁻¹) t) =
      Block.scale (MonoidAlgebra.of ℤ F (π g)⁻¹) (Block.changeRing (ring π) t)
    rw [Block.change_scale,letter,map_inv])

theorem push_mark (π : G →* F) : push π (Tag.mark G Three) = Tag.mark F Three := by
  rw [Tag.mark,push,SemidirectProduct.map_inl,Block.change_center,map_one]
  rfl

theorem push_outer (π : G →* F) (x : G) : push π (inr x) = inr (π x) := by
  rw [push,SemidirectProduct.map_inr]

abbrev Key (I : Type) := Labels 3 (I ⊕ I)
abbrev Slot (I : Type) := Option (Key I)

def inside (G : Type) [Group G] : J (MonoidAlgebra ℤ G) Three →* Integral G Three :=
  inl.comp (J (MonoidAlgebra ℤ G) Three).subtype

def generator (u : I → G) : Slot I → J (MonoidAlgebra ℤ G) Three
  | none => ⟨Block.center 1, Block.center_mem _ _⟩
  | some i => tagGen 3 (ringGen u) i

def listAt (u : I → G) (j : Slot I) := inside G (generator u j)

theorem list_mark (u : I → G) : listAt u none = Tag.mark G Three := rfl

theorem center (u : I → G) (j : Slot I) : Commute (listAt u none) (listAt u j) :=
  (show Commute ((generator u none).val) ((generator u j).val) from
    Block.central 1 _).map inl

theorem generate (u : I → G) (hu : Subgroup.closure (Set.range u) = ⊤) :
    Subgroup.closure (Set.range (generator u)) = ⊤ := by
  apply top_unique
  rw [← groupRing_generates (by decide : 3 ≤ 3) u hu]
  apply Subgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨some i,rfl⟩

theorem list_mem (u : I → G) (j : Slot I) : listAt u j ∈ jointEL G Three :=
  (generator u j).property

theorem inr_mem (g : G) : (inr g : Integral G Three) ∈ jointEL G Three :=
  (J _ _).one_mem

theorem spell (u : I → G) (hu : Subgroup.closure (Set.range u) = ⊤)
    (g : Integral G Three) (hg : g ∈ jointEL G Three) (j : Slot I) :
    ∃ w : W (Slot I), g * listAt u j * g⁻¹ = word (Atom.orient (listAt u)) w := by
  let z := g * listAt u j * g⁻¹
  have hz : z ∈ jointEL G Three := (jointEL G Three).mul_mem
    ((jointEL G Three).mul_mem hg (list_mem u j)) ((jointEL G Three).inv_mem hg)
  let t : J (MonoidAlgebra ℤ G) Three := ⟨z.left,hz⟩
  have ht : z = inside G t := by
    have h1 : z.right = 1 := by
      change g.right * 1 * g.right⁻¹ = 1
      rw [mul_one,mul_inv_cancel]
    exact SemidirectProduct.ext rfl h1
  obtain ⟨w,hw⟩ := ChartsRecovery.represents (generator u) (generate u hu) t
  refine ⟨w,ht.trans ?_⟩
  unfold listAt
  rw [word_hom,hw]

abbrev Ambient (I : Type) := Integral (FreeGroup I) Three

def tag (I : Type) : Slot I → Ambient I := listAt FreeGroup.of

theorem tag_mark (I : Type) : tag I none = Tag.mark (FreeGroup I) Three := rfl

theorem tag_spell (x : Ambient I) (hx : x ∈ jointEL (FreeGroup I) Three) (j : Slot I)
    (s : Bool) :
    ∃ w : W (Slot I), (if s then x⁻¹ else x) * tag I j * (if s then x else x⁻¹) =
      word (Atom.orient (tag I)) w := by
  have hg : Subgroup.closure (Set.range (FreeGroup.of : I → FreeGroup I)) = ⊤ :=
    FreeGroup.closure_range_of I
  cases s
  · exact spell _ hg _ hx j
  · simpa [tag] using spell _ hg _ ((jointEL _ Three).inv_mem hx) j

def specialize (φ : I → F) : Ambient I →* Tag.Integral F Three := push (FreeGroup.lift φ)

theorem specialize_mark (φ : I → F) :
    specialize φ (tag I none) = Tag.mark F Three :=
  push_mark _

theorem specialize_letter (φ : I → F) (x : I) :
    specialize φ (inr (FreeGroup.of x)) = inr (φ x) := by
  rw [specialize,push_outer,FreeGroup.lift.of]

end LinearTest.Hon
