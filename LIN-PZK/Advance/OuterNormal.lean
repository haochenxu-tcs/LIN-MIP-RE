import Advance.OuterJoint
import Advance.OuterFactor

/-! Exact consequences in the finite presentation. A priori only the
image of the root cover is normalized. No automorphism of the cover
itself is assumed. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw
open scoped Classical

variable (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]

theorem jointWordIn (w : W (Source r p J)) :
    word (Atom.orient (jointGen r p J)) (rename rootOf w) ∈ (jointPhi r p J).range := by
  rw [rename_eval]
  simp only [← jointPhi_of]
  rw [word_hom]
  exact ⟨_,rfl⟩

theorem jointBitIn (j : J) :
    jointGen r p J (bitLabel r p j) ∈ (jointPhi r p J).range := by
  have h := jointCheck r p J (u:=single (bitLabel r p j))
    (v:=rename rootOf (bit_expression r p j).choose) (.inl j) rfl
  rw [eval_single] at h
  rw [h]
  exact jointWordIn _ _ _ _

theorem jointBitCentral (j : J) {a : Joint r p J} (ha : a ∈ (jointPhi r p J).range) :
    Commute (jointGen r p J (bitLabel r p j)) a := by
  have he : (jointPhi r p J).range ≤
      Subgroup.centralizer {jointGen r p J (bitLabel r p j)} := by
    apply OuterKit.on_generators _ _ (PresentedGroup.closure_range_of _)
    rintro ⟨b,z⟩
    rw [jointPhi_of,Subgroup.mem_centralizer_iff]
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    have h := jointCheck r p J
      (u := single (bitLabel r p j) ++ single (rootOf (b,z)))
      (v := single (rootOf (b,z)) ++ single (bitLabel r p j))
      (.inr (.inl (j,b,z,z none))) rfl
    simpa only [MarkerWord.append,eval_single] using h
  exact Subgroup.mem_centralizer_iff.mp (he ha) _ (Set.mem_singleton _)

def asSource (a : Three) (h : H r p J) : Source r p J :=
  (a, if a = 0 then h.1 else fun _ => h.2)

theorem jointAlias (a : Three) (h : H r p J) :
    jointGen r p J (outerRoot a h) = jointGen r p J (rootOf (asSource r p J a h)) := by
  let z := asSource r p J a h
  have he : baseCoeff a h = baseCoeff a (z.2,z.2 none) := by
    by_cases ha : a = 0 <;> simp [z,asSource,baseCoeff,ha]
  let y : Alias r p J := ⟨(a,h,z.2,z.2 none),he⟩
  have hr := jointEval r p J (w:=aliasWord y)
    ⟨_,Finset.mem_union_left _ (includes_alias y),rfl⟩
  rw [aliasWord,rel,MarkerWord.append,inv_eval,eval_single,eval_single,mul_inv_eq_one] at hr
  exact hr

theorem jointTransport (x : Controls r) (z : Source r p J) (s : Bool) :
    word (Atom.orient (jointGen r p J))
      [(chartLabel x,!s),(rootOf z,true),(chartLabel x,s)] ∈ (jointPhi r p J).range := by
  let w := (chart_expression (if s then (motion x)⁻¹ else motion x) z.1 (z.2,z.2 none)).choose
  rw [jointCheck r p J (u:=[(chartLabel x,!s),(rootOf z,true),(chartLabel x,s)])
    (v:= rename rootOf w) (.inr (.inr (x,s,z.1,z.2,z.2 none))) rfl]
  exact jointWordIn _ _ _ _

theorem jointNormalizes :
    (jointChart r p J).range ≤ (jointPhi r p J).range.normalizer := by
  apply OuterKit.on_generators _ _ (PresentedGroup.closure_range_of _)
  intro x
  rw [jointChart_of]
  apply OuterKit.normalizes _ _ (PresentedGroup.closure_range_of _)
  · intro z
    rw [jointPhi_of]
    simpa only [word,Atom.orient,Bool.false_eq_true,ite_true,ite_false,
      Bool.not_false,mul_one,← mul_assoc] using jointTransport r p J x z false
  · intro z
    rw [jointPhi_of]
    simpa only [word,Atom.orient,Bool.false_eq_true,ite_true,ite_false,
      Bool.not_true,mul_one,← mul_assoc] using jointTransport r p J x z true

theorem jointSpan : (jointPhi r p J).range ⊔ (jointChart r p J).range = ⊤ := by
  apply top_unique
  rw [← jointGen_closure r p J]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  rcases x with g|j|⟨a,h⟩|u
  · apply Subgroup.mem_sup_right
    exact ⟨PresentedGroup.of (.inl g),jointChart_of r p J (.inl g)⟩
  · exact Subgroup.mem_sup_left (jointBitIn r p J j)
  · apply Subgroup.mem_sup_left
    exact ⟨_,(jointPhi_of _ _ _ _).trans (jointAlias r p J a h).symm⟩
  · apply Subgroup.mem_sup_right
    exact ⟨PresentedGroup.of (.inr u),jointChart_of r p J (.inr u)⟩

theorem jointNormal : (jointPhi r p J).range.Normal := by
  rw [← Subgroup.normalizer_eq_top_iff]
  apply top_unique
  rw [← jointSpan r p J]
  exact sup_le Subgroup.le_normalizer (jointNormalizes r p J)

theorem jointFactors (x : Joint r p J) :
    ∃ a b, jointPhi r p J a * jointChart r p J b = x :=
  OuterKit.factor _ _ (jointNormalizes r p J) (jointSpan r p J) x

theorem jointT : RelativeT.Property (Joint r p J) ⊤ :=
  OuterKit.factor_property _ _ (phiT r p J) (chartT r) (jointFactors r p J)

theorem jointPhiT : RelativeT.Property (jointPhi r p J).range ⊤ :=
  Levi.quotient_property (phiT r p J) (jointPhi r p J).rangeRestrict
    (jointPhi r p J).rangeRestrict_surjective

end LinearTest.Hon.Generate
