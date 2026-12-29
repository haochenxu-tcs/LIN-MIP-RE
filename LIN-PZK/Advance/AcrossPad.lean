import Advance.AcrossCore

/-! # A common ambient space retaining the original points literally

Only the unused points of each new component are added. The embedding
of the old ambient set has asymptotically full range, unlike an embedding
which adds disjoint copies of the old components as well. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery PanelRepair Pruning Finset
open scoped Classical Topology

namespace Halo
variable {X W Z R : Type}
abbrev Extra (α : X ↪ W) := {w : W // w ∉ Set.range α}

def base (Z R : Type) : Z ↪ Z ⊕ R := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩

def move (R : Type) (U : Perm Z) : Perm (Z ⊕ R) := Equiv.sumCongr U (Equiv.refl R)

theorem move_base (U : Perm Z) (z : Z) :
    move R U (base Z R z) = base Z R (U z) := rfl

theorem move_fixed (U : Perm Z) (w : R) : move R U (.inr w) = .inr w := rfl

def place (e : X ↪ Z) (α : X ↪ W) (k : Extra α ↪ R) : W ↪ Z ⊕ R where
  toFun w := if h : w ∈ Set.range α then .inl (e h.choose) else .inr (k ⟨w,h⟩)
  inj' := by
    intro w v
    dsimp only
    split
    next hw =>
      split
      next hv =>
        intro he
        have hc := e.injective (Sum.inl.inj he)
        exact hw.choose_spec.symm.trans ((congrArg α hc).trans hv.choose_spec)
      next => simp
    next hw =>
      split
      next => simp
      next hv =>
        intro he
        exact congrArg Subtype.val (k.injective (Sum.inr.inj he))

theorem place_old (e : X ↪ Z) (α : X ↪ W) (k : Extra α ↪ R) (x : X) :
    place e α k (α x) = base Z R (e x) := by
  have h : α x ∈ Set.range α := ⟨x,rfl⟩
  simp only [place,Function.Embedding.coeFn_mk,dif_pos h,α.injective h.choose_spec]
  rfl

theorem place_new (e : X ↪ Z) (α : X ↪ W) (k : Extra α ↪ R) (x : Extra α) :
    place e α k x.val = Sum.inr (k x) := by
  simp only [place,Function.Embedding.coeFn_mk,dif_neg x.property]

theorem place_disjoint {Y V : Type} {e : X ↪ Z} {f : Y ↪ Z}
    {α : X ↪ W} {β : Y ↪ V} {k : Extra α ↪ R} {j : Extra β ↪ R}
    (he : Disjoint (Set.range e) (Set.range f))
    (hk : Disjoint (Set.range k) (Set.range j)) :
    Disjoint (Set.range (place e α k)) (Set.range (place f β j)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨w,rfl⟩ ⟨v,eq⟩
  simp only [place,Function.Embedding.coeFn_mk] at eq
  split at eq <;> split at eq
  · exact Set.disjoint_left.mp he ⟨_,rfl⟩ ⟨_,Sum.inl.inj eq⟩
  · cases eq
  · cases eq
  · exact Set.disjoint_left.mp hk ⟨_,rfl⟩ ⟨_,Sum.inr.inj eq⟩

theorem image_mass [Fintype W] [Fintype Z] [Nonempty W] (e : W ↪ Z) (s : Set W) :
    density (e '' s) * (Fintype.card Z : ℝ) = density s * Fintype.card W := by
  haveI : Nonempty Z := Nonempty.map e inferInstance
  have he : points (e '' s) = (points s).image e := by ext; simp [Set.mem_image]
  rw [density,density,he,card_image_of_injective _ e.injective,
    div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem image_small [Fintype W] [Fintype Z] [Nonempty W] (e : W ↪ Z) (s : Set W) :
    density (e '' s) ≤ density s := by
  haveI : Nonempty Z := Nonempty.map e inferInstance
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card Z)
  rw [image_mass]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fintype.card_le_of_injective e e.injective))
    (density_nonneg _)

end Halo

namespace Padding
open Halo

variable {X Y Z W V : ℕ → Type}
    (e : ∀ i, X i ↪ Z i) (f : ∀ i, Y i ↪ Z i)
    (α : ∀ i, X i ↪ W i) (β : ∀ i, Y i ↪ V i)

abbrev Tail (i : ℕ) := Extra (α i) ⊕ Extra (β i)
abbrev Space (Z : ℕ → Type) (i : ℕ) := Z i ⊕ Tail α β i

def pair : Padding e f α β (Space α β Z) where
  old i := base _ _
  src i := place (e i) (α i) ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  dst i := place (f i) (β i) ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  src_eq i x := (place_old _ _ _ x).symm
  dst_eq i y := (place_old _ _ _ y).symm

def extend (U : ∀ i, Perm (Z i)) (i : ℕ) : Perm (Space α β Z i) := move _ (U i)

theorem extend_eq (U : ∀ i, Perm (Z i)) (i : ℕ) (z : Z i) :
    extend α β U i ((pair e f α β).old i z) = (pair e f α β).old i (U i z) := rfl

theorem pair_disjoint (i : ℕ) (he : Disjoint (Set.range (e i)) (Set.range (f i))) :
    Disjoint (Set.range ((pair e f α β).src i)) (Set.range ((pair e f α β).dst i)) := by
  apply place_disjoint he
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  cases h

variable [∀ i, Fintype (Z i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
    [∀ i, Nonempty (W i)] [∀ i, Nonempty (V i)]

theorem pair_price (i : ℕ) :
    density (Set.range ((pair e f α β).old i))ᶜ ≤
      density (Set.range (α i))ᶜ + density (Set.range (β i))ᶜ := by
  let D := pair e f α β
  refine (density_union_bound ?_).trans (add_le_add (image_small (D.src i) _)
    (image_small (D.dst i) _))
  rintro (z|x|y) hz
  · exact (hz ⟨z,rfl⟩).elim
  · exact Or.inl ⟨x.val,x.property,place_new (e i) (α i) ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩ x⟩
  · exact Or.inr ⟨y.val,y.property,place_new (f i) (β i) ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩ y⟩

theorem pair_full (ha : FullRange α) (hb : FullRange β) :
    FullRange (pair e f α β).old := by
  have ht := ha.add hb
  rw [add_zero] at ht
  exact squeeze_zero (fun _ => density_nonneg _) (pair_price e f α β) ht

end Padding
end LinearTest.Path
