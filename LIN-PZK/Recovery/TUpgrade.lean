import Recovery.TUnit
import Recovery.TApproach
import LinearTest.SmoothTagGen
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Property (T) for the elementary group of rank three

The proof applies to a finitely generated unital associative ring, with no
commutativity or residual finiteness hypothesis. Only the integral group
SL₃(ℤ) uses the sum-of-squares certificate. For the tag groups the needed
ring generators are the two signed copies of the free generators. -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open RelativeT
variable {R : Type} [Ring R] {m : ℕ}

def columns (v : Fin m → R) : Lines (EL₃ R) R m where
  A := a
  B := b
  roots := roots₁
  u := word v
  s := fun i => e (v i)
  p := f 1
  q := e 1
  sA := fun _ _ => ea _ _
  sB := by
    intro i l
    rw [eb]
    simp [word]
  pA := by intro r;rw [fa,one_mul]
  pB := fb _
  qB := by intro r;rw [eb,one_mul]
  qA := ea _

def rows (v : Fin m → R) : Lines (EL₃ R) R m where
  A := c
  B := d
  roots := roots₂
  u := fun l => word v l.reverse
  s := fun i => f (-v i)
  p := e (-1)
  q := f (-1)
  sA := fun _ _ => fc _ _
  sB := by
    intro i l
    rw [fd]
    simp [word]
  pA := by intro r;rw [ec,mul_neg_one,neg_neg]
  pB := ed _
  qB := by intro r;rw [fd,mul_neg_one,neg_neg]
  qA := fc _

theorem generated (v : Fin m → R) (hv : Subring.closure (Set.range v) = ⊤) :
    RelativeT.Property (EL₃ R) ⊤ := by
  intro E _ _ _ π x hx hx'
  obtain ⟨y,hy,hd,hy'⟩ := integral π x hx'
  have hpos (n : ℕ) {i j : Fin 3} (h : i ≠ j) :
      π (rootAt h (1:R)) (y n) = y n := by simpa using hy n h 1
  have hneg (n : ℕ) {i j : Fin 3} (h : i ≠ j) :
      π (rootAt h (-1:R)) (y n) = y n := by simpa using hy n h (-1)
  refine finish π x y hx hd ?_ ?_
  · apply (columns v).approach π (word_closure v hv) y _ _ _ _ hy'
    all_goals intro n; exact hpos n _
  · apply (rows v).approach π (reverse_closure v hv) y _ _ _ _ hy'
    · intro n; exact hneg n _
    · intro n; exact hneg n _
    · intro n; exact hpos n _
    · intro n; exact hpos n _

theorem elementary_property {I : Type} [Fintype I]
    (v : I → R) (hv : Subring.closure (Set.range v) = ⊤) :
    RelativeT.Property (EL₃ R) ⊤ := by
  classical
  let t := (Fintype.equivFin I).symm
  apply generated (v ∘ t)
  rwa [Set.range_comp,t.surjective.range_eq,Set.image_univ]

theorem group_ring_property {I G : Type} [Fintype I] [Group G] (a : I → G)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    RelativeT.Property (Tag.EL (MonoidAlgebra ℤ G) (Fin 3)) ⊤ :=
  elementary_property _ (Levi.TagPart.ringGen_closure a ha)

theorem el_property (I : Type) [Fintype I] :
    RelativeT.Property (Tag.EL (MonoidAlgebra ℤ (FreeGroup I)) (Fin 3)) ⊤ :=
  group_ring_property FreeGroup.of (FreeGroup.closure_range_of I)

end LinearTest.Kazhdan.Upgrade
