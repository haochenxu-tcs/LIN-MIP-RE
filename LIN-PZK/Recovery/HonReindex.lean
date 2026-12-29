import LinearTest.BitModule

/-! # Reindexing the copies and specializing the binary coefficient tags -/
noncomputable section
namespace LinearTest.Hon.Lift
open BitGame SemidirectProduct
open scoped Classical

variable {G F J I : Type} [Group G] [Group F] (π : G →* F) (e : J ≃ I)

abbrev Copies (G J : Type) [Group G] := Tag.Bits.Copies (MonoidAlgebra (ZMod 2) G) Three J

def copy : Copies G J →* Copies F I where
  toFun x i := Tag.Block.changeRing (Tag.Bits.quotient (ZMod 2) π) (x (e.symm i))
  map_one' := by funext i; simp
  map_mul' x y := by funext i; simp

def tags : Tags G J →* Tags F I :=
  SemidirectProduct.map (copy π e) π (fun g => by
    ext1 x
    funext i
    change Tag.Block.changeRing (Tag.Bits.quotient (ZMod 2) π)
      (Tag.Block.scale (MonoidAlgebra.of (ZMod 2) G g⁻¹) (x (e.symm i))) =
      Tag.Block.scale (MonoidAlgebra.of (ZMod 2) F (π g)⁻¹)
        (Tag.Block.changeRing (Tag.Bits.quotient (ZMod 2) π) (x (e.symm i)))
    rw [Tag.Block.change_scale,Tag.Bits.quotient_generator,map_inv]
    rfl)

theorem tags_inr (g : G) : tags π e (inr g) = inr (π g) := by
  rw [tags,SemidirectProduct.map_inr]

theorem tags_bit [DecidableEq J] [DecidableEq I] (j : J) :
    tags π e (inl (Tag.Bits.originalMark (ZMod 2) G Three j)) =
      inl (Tag.Bits.originalMark (ZMod 2) F Three (e j)) := by
  rw [tags,SemidirectProduct.map_inl]
  congr 1
  funext i
  by_cases h : i = e j
  · subst i
    change Tag.Block.changeRing (Tag.Bits.quotient (ZMod 2) π)
      (Tag.Bits.originalMark (ZMod 2) G Three j (e.symm (e j))) = _
    rw [Equiv.symm_apply_apply]
    simp [Tag.Bits.originalMark,Tag.Block.change_center]
  · have hh : e.symm i ≠ j := fun he => h (by rw [← he,Equiv.apply_symm_apply])
    simp [copy,Tag.Bits.originalMark,h,hh]

end LinearTest.Hon.Lift
