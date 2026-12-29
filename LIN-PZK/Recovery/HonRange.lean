import Recovery.HonShared
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! # Removing all linear dependencies from the wide root label

The label map has a linear section on its image. The image dimension
bound is uniform in the prime. The sampler tests the equality of each
label with the corresponding representative from this section.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 380000
namespace LinearTest.Hon.Generate
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel
open scoped Classical Topology
attribute [local irreducible] System.time

abbrev Wide (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] :=
  LinearMap.range (coeffMap r p J)

variable (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]

def sectionMap : Wide r p J →ₗ[ZMod p] Space r p J :=
  ((coeffMap r p J).rangeRestrict.exists_rightInverse_of_surjective
    (coeffMap r p J).range_rangeRestrict).choose

theorem section_left : Function.LeftInverse (coeffMap r p J).rangeRestrict (sectionMap r p J) :=
  LinearMap.congr_fun ((coeffMap r p J).rangeRestrict.exists_rightInverse_of_surjective
    (coeffMap r p J).range_rangeRestrict).choose_spec

instance wideFinite : Fintype (Wide r p J) :=
  Fintype.ofInjective (sectionMap r p J) (section_left r p J).injective

def exponent (r : ℕ) (J : Type) [Fintype J] := Fintype.card (Names r J)

theorem degree :
    1 ≤ exponent r J ∧ p ≤ Fintype.card (Wide r p J) ∧
      Fintype.card (Wide r p J) ≤ p ^ exponent r J := by
  have hc := Fintype.card_le_of_injective _ (section_left r p J).injective
  have hp : Fintype.card (Space r p J) = p ^ exponent r J := by
    rw [Fintype.card_fun,ZMod.card]
    rfl
  let w := (coeffMap r p J).rangeRestrict (Pi.single none 1)
  have hw : w ≠ 0 := by
    intro he
    have ht := congrArg Subtype.val he
    change coeffMap r p J (Pi.single none 1) = 0 at ht
    rw [direction,generators] at ht
    exact one_ne_zero ht
  have hv : Function.Injective (fun c : ZMod p => c • w) :=
    smul_left_injective _ hw
  have hm := Fintype.card_le_of_injective _ hv
  rw [ZMod.card] at hm
  exact ⟨Fintype.card_pos,hm,hc.trans_eq hp⟩

variable {r p J} {k : ℕ}

def normalized (a : Three) (h : H r p J) : H r p J :=
  if a = 0 then (sectionMap r p J ((coeffMap r p J).rangeRestrict h.1),0) else (0,h.2)

theorem normalized_eq (a : Three) (h : H r p J) :
    baseCoeff a h = baseCoeff a (normalized a h) := by
  by_cases he : a = 0
  · simp only [baseCoeff,normalized,if_pos he]
    exact (congrArg Subtype.val (section_left r p J ((coeffMap r p J).rangeRestrict h.1))).symm
  · simp [baseCoeff,normalized,he]

theorem normalized_checked (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Lift.Laws (directionMap r p J)) (a : Three) (h : H r p J) :
    (concrete k p σ P C).Has (.raw (rel (single (rootName a h))
      (single (rootName a (normalized a h))))) := by
  let z : Alias r p J := ⟨(a,h,normalized a h),normalized_eq a h⟩
  exact ⟨.inr ⟨⟨aliasWord z,alias_eq z⟩,Finset.mem_union_left _ (includes_alias z)⟩,rfl⟩

end LinearTest.Hon.Generate
