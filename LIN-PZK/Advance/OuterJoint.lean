import Advance.OuterChart

/-! A single finite presentation in the full outer alphabet. The two
covers use precisely the words supplied to the sampler. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw
open scoped Classical

namespace OuterKit
variable {I : Type} {A : Type} [Group A]

def literal (v : I → A) (C : Finset {w : W I // word (Atom.orient v) w = 1}) :
    Finset (FreeGroup I) :=
  C.image (fun z => FreeGroup.mk z.val)

theorem literal_true (v : I → A) (C : Finset {w : W I // word (Atom.orient v) w = 1}) :
    ∀ x ∈ literal v C, FreeGroup.lift v x = 1 := by
  intro x hx
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
  rw [Recovery.eval_word]
  exact w.property

theorem literal_eval (v : I → A) (C : Finset {w : W I // word (Atom.orient v) w = 1})
    {w : W I} (hw : ∃ z ∈ C, z.val = w) :
    word (Atom.orient (PresentedGroup.of (rels := (literal v C : Set (FreeGroup I))))) w = 1 := by
  obtain ⟨z,hz,rfl⟩ := hw
  rw [← Recovery.eval_word,← FreeGroup.lift.unique (f:=PresentedGroup.of) (PresentedGroup.mk (literal v C : Set (FreeGroup I)))
    (fun _ => rfl)]
  exact PresentedGroup.one_of_mem (Finset.mem_image_of_mem _ hz)

end OuterKit

variable (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]

def chartInto : ChartGroup r →* OuterGroup r p J :=
  (Lift.diagonal r p J).comp SemidirectProduct.inr

def chartC : Laws (directionMap r p J) :=
  OuterKit.install motion (group (directionMap r p J)) (chartInto r p J)
    chartLabel chartLabel_eval (chartR r) (chartR_true r)

def square (j : J) : W (Symbols r p J) :=
  single (bitLabel r p j) ++ single (bitLabel r p j)

theorem square_eq (j : J) :
    word (Atom.orient (group (directionMap r p J))) (square r p J j) = 1 := by
  rw [square,MarkerWord.append,eval_single]
  change Lift.diagonal r p J (includeTags r J (mark r j)) *
    Lift.diagonal r p J (includeTags r J (mark r j)) = 1
  rw [← map_mul,← map_mul,mark_square,map_one,map_one]

def squareC : Laws (directionMap r p J) :=
  Finset.univ.image (fun j => ⟨square r p J j,square_eq r p J j⟩)

def fixedC : Laws (directionMap r p J) :=
  phiC r p J ∪ (chartC r p J ∪ squareC r p J)

theorem fixedC_phi : phiC r p J ⊆ fixedC r p J := Finset.subset_union_left

def jointR : Finset (FreeGroup (Symbols r p J)) :=
  OuterKit.literal (group (directionMap r p J)) (required r p J ∪ fixedC r p J)

abbrev Joint := PresentedGroup (jointR r p J : Set (FreeGroup (Symbols r p J)))

def jointGen (x : Symbols r p J) : Joint r p J := PresentedGroup.of x

theorem jointGen_closure : Subgroup.closure (Set.range (jointGen r p J)) = ⊤ :=
  PresentedGroup.closure_range_of _

theorem jointTrue : ∀ x ∈ jointR r p J, FreeGroup.lift (group (directionMap r p J)) x = 1 :=
  OuterKit.literal_true _ _

theorem jointEval {w : W (Symbols r p J)}
    (hw : ∃ z ∈ required r p J ∪ fixedC r p J, z.val = w) :
    word (Atom.orient (jointGen r p J)) w = 1 :=
  OuterKit.literal_eval _ _ hw

theorem jointCheck {u v : W (Symbols r p J)} (x : EntryName r p J) (hx : check x = rel u v) :
    word (Atom.orient (jointGen r p J)) u = word (Atom.orient (jointGen r p J)) v := by
  have h := jointEval r p J ⟨_,Finset.mem_union_left _ (includes x),hx⟩
  rwa [rel,MarkerWord.append,inv_eval,mul_inv_eq_one] at h

theorem jointPhiLaw :
    ∀ x ∈ phiR r p J, FreeGroup.lift (fun z => jointGen r p J (rootOf z)) x = 1 := by
  intro x hx
  obtain ⟨w,hw,he⟩ := phiInstalled r p J hx
  have h := jointEval r p J ⟨w,Finset.mem_union_right _ (fixedC_phi r p J hw),he⟩
  rwa [rename_eval,OuterKit.syntax_eval] at h

def jointPhi : PhiCover r p J →* Joint r p J := PresentedGroup.toGroup (jointPhiLaw r p J)

theorem jointPhi_of (z : Source r p J) :
    jointPhi r p J (PresentedGroup.of z) = jointGen r p J (rootOf z) :=
  PresentedGroup.toGroup.of (jointPhiLaw r p J)

theorem jointChartLaw :
    ∀ x ∈ chartR r, FreeGroup.lift (fun z => jointGen r p J (chartLabel z)) x = 1 := by
  intro x hx
  obtain ⟨w,hw,he⟩ := OuterKit.installed motion (group (directionMap r p J))
    (chartInto r p J) chartLabel chartLabel_eval (chartR r) (chartR_true r) hx
  have h := jointEval r p J ⟨w,Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_union_left _ hw)),he⟩
  rwa [rename_eval,OuterKit.syntax_eval] at h

def jointChart : ChartCover r →* Joint r p J := PresentedGroup.toGroup (jointChartLaw r p J)

theorem jointChart_of (x : Controls r) :
    jointChart r p J (PresentedGroup.of x) = jointGen r p J (chartLabel x) :=
  PresentedGroup.toGroup.of (jointChartLaw r p J)

theorem jointBitSquare (j : J) :
    jointGen r p J (bitLabel r p j) * jointGen r p J (bitLabel r p j) = 1 := by
  have hw : (⟨_,square_eq r p J j⟩ : {w : W (Symbols r p J) //
      word (Atom.orient (group (directionMap r p J))) w = 1}) ∈ squareC r p J :=
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have h := jointEval r p J (w:=square r p J j)
    ⟨_,Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hw)),rfl⟩
  rwa [square,MarkerWord.append,eval_single] at h

end LinearTest.Hon.Generate
