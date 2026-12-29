import Recovery.MassIncidence
import LinearTest.StarOrbits

/-! # Auxiliary symmetry on the labelled incidence model -/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open Star Pruning
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {L X : Type} [Group L] [MulAction L X]
    (P : Atlas p L X)

theorem braid (i : F X) (h : ¬ P.erased i) :
    flip X (P.swap (flip X i)) = P.swap (flip X (P.swap i)) := not_ne_iff.mp h

theorem erase_flip (i : F X) : P.erased (flip X i) ↔ P.erased i := by
  have ht : Function.Involutive (flip X) := flip_inv
  have hs : Function.Involutive P.swap := P.swap_inv
  unfold erased
  rw [ht i]
  apply not_congr
  constructor
  · intro h
    have he := congrArg P.swap h
    rw [hs _] at he
    exact he.symm
  · intro h
    have he := congrArg P.swap h
    rw [hs _] at he
    exact he.symm

theorem erase_swap (i : F X) : P.erased (P.swap i) ↔ P.erased i := by
  have ht : Function.Involutive (flip X) := flip_inv
  have hs : Function.Involutive P.swap := P.swap_inv
  unfold erased
  rw [hs i]
  apply not_congr
  constructor
  · intro h
    have he := congrArg (flip X) h
    rw [ht _] at he
    exact he.symm
  · intro h
    have he := congrArg (flip X) h
    rw [ht _] at he
    exact he.symm

theorem no_loop (i : F X) : P.base i ≠ P.base (P.swap i) :=
  fun h => P.distinct _ (congrArg Sigma.fst h.symm)

def flagAction (L X : Type) [Group L] [MulAction L X] : MulAction L (F X) where
  smul a i := (a • i.1,i.2)
  one_smul := by rintro ⟨x,t⟩; change ((1:L) • x,t) = (x,t); rw [one_smul]
  mul_smul a b i := Prod.ext (mul_smul a b i.1) rfl

def vertexAction : MulAction L P.V where
  smul a i := ⟨i.1,a • i.2⟩
  one_smul := by
    rintro ⟨i,v⟩
    change (⟨i,(1:L) • v⟩ : P.V) = ⟨i,v⟩
    rw [one_smul]
  mul_smul := by
    rintro a b ⟨i,v⟩
    change (⟨i,(a*b) • v⟩ : P.V) = ⟨i,a • b • v⟩
    rw [mul_smul]

def edgeAction (L X : Type) [Group L] [MulAction L X] : MulAction L (E X) where
  smul a i := (i.1,(fun x => a • x) '' i.2)
  one_smul := by
    rintro ⟨t,S⟩
    change (t,(fun x => (1:L) • x) '' S) = (t,S)
    simp
  mul_smul := by
    rintro a b ⟨t,S⟩
    change (t,(fun x => (a*b) • x) '' S) =
      (t,(fun x => a • x) '' ((fun x => b • x) '' S))
    simp [Set.image_image,mul_smul]

section
local instance : MulAction L (F X) := flagAction L X
local instance : MulAction L (E X) := edgeAction L X
local instance : MulAction L P.V := P.vertexAction

theorem swap_smul (a : L) (i : F X) : P.swap (a • i) = a • P.swap i :=
  Prod.ext (P.commute a i.2 i.1) rfl

theorem flip_smul (a : L) (i : F X) : flip X (a • i) = a • flip X i := rfl

theorem action : P.geometry.Action L := by
  refine ⟨?_,?_,P.swap_smul,flip_smul,?_,P.erase_swap,P.reverse,?_,?_⟩
  · rintro a ⟨x,i,b⟩
    obtain ⟨⟨v,w⟩,rfl⟩ := (P.j i).chart.surjective x
    change P.base (a • (P.j i).chart (v,w),i,b) = a • P.base ((P.j i).chart (v,w),i,b)
    rw [← (P.j i).equivariant,P.at_chart,P.at_chart]
    rfl
  · rintro a ⟨x,t⟩
    change (t,Set.range fun d => P.move t d (a • x)) =
      (t,(fun y => a • y) '' Set.range (fun d => P.move t d x))
    rw [← Set.range_comp]
    simp only [Function.comp_def,P.move_equiv]
  · intro a i
    change P.erased (a • i) ↔ P.erased i
    unfold erased
    simp only [flip_smul,P.swap_smul,ne_eq]
    exact not_congr (MulAction.injective a).eq_iff
  · rintro ⟨i,v⟩ a b h
    change (⟨i,a • v⟩ : P.V) = ⟨i,b • v⟩ at h
    exact (P.j i).free v (eq_of_heq (Sigma.mk.inj h).2)
  · intro a i h
    exact P.distinct i.2 (congrArg Sigma.fst h.symm)

end
end LinearTest.PanelRepair.Atlas
