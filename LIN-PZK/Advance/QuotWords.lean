import Advance.QuotConcrete
import Advance.OuterLimits

/-! Evaluate the same six-letter panel words in the Kazhdan cover,
in the elementary group and on the sampler's readout. In particular, the
central commutator is not an extra generator and duplicate root names are
removed using checked alias equations. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000
namespace LinearTest.Hon.FiniteImage
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel Generate Equiv
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]

def pick (a : Three) (x : H r p J) : Source r p J :=
  (a, if a = 0 then x.1 else Pi.single none x.2)

def spellName : Native r J (H r p J) → Source r p J
  | some (.inr (.inr (a,.inl (.inl x)))) => pick a x
  | _ => (0,0)

theorem spell_root (a : Three) (x : H r p J) :
    phiGen r p J (spellName (rootName a x)) = root (next_ne a) (baseCoeff a x) := by
  have er : spellName (r:=r) (J:=J) (rootName a x) = pick a x := rfl
  rw [er]
  by_cases h : a = 0 <;> simp [phiGen,Generate.letter,pick,h,root,baseCoeff]

def coded (a : Three) (x : Coord p (Space r p J)) : W (Source r p J) :=
  rename spellName (wordAt a x)

theorem coded_phi (a : Three) (x : Coord p (Space r p J)) :
    word (orient (phiGen r p J)) (coded a x) =
    tri a (baseCoeff a x.1) (baseCoeff (BitGame.next a) x.2.1)
      (baseCoeff a (left a x.2.2) * baseCoeff (BitGame.next a) (right a x.2.2)) := by
  unfold coded tri
  rw [rename_eval,← commutator (next_ne a) (next_ne (BitGame.next a))]
  simp only [wordAt,word,orient,if_true,Bool.false_eq_true,if_false,mul_one,
    spell_root,bracket,mul_assoc]

def coverWord (i : Three) (g : groupAt r p J i) : W (Source r p J) :=
  rename spellName (localWord r p J i g)

def liftPair (i : Three) (g : groupAt r p J i) : PhiCover r p J :=
  PresentedGroup.mk (↑(phiR r p J) : Set (FreeGroup (Source r p J))) (FreeGroup.mk (coverWord i g))

variable (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
include hs

theorem pick_close (a : Three) (x : H r p J) :
    Panel.Close l (fun i => onRoots σ P C B S i (spellName (rootName a x)))
      (rootSeq (concrete k p σ P C) B S a x) := by
  let y := (pick a x).2
  have he : normalized a (y,y none) = normalized a x := by
    by_cases h : a = 0 <;> simp [normalized,y,pick,h]
  have hh := normalized_limit σ P C B ℓ hs a (y,y none)
  rw [he] at hh
  exact hh.trans (normalized_limit σ P C B ℓ hs a x).symm

theorem coded_close (a : Three) (x : Coord p (Space r p J)) :
    Panel.Close l (fun i => word (orient (onRoots σ P C B S i)) (coded a x))
      (pairs (concrete k p σ P C) B S a x) := by
  have h := pick_close σ P C B ℓ hs
  have ht := ((h (BitGame.next a) x.2.1).mul (h a x.1)).mul
    ((h a (left a x.2.2)).comm (h (BitGame.next a) (right a x.2.2)))
  simpa only [pairs,System.runWord,coded,rename_eval,wordAt,word,orient,if_true,
    Bool.false_eq_true,if_false,mul_one,rootSeq,bracket,mul_assoc] using ht

variable (hc : phiC r p J ⊆ C)
include hc

theorem liftPair_close (a : Three) (x : groupAt r p J a) :
    Panel.Close l (fun i => phiPerm σ P C B S i (liftPair a x))
      (fun i => run (concrete k p σ P C) B S a i x) := by
  refine Panel.Close.trans (phiPerm_word σ P C B ℓ hs hc (coverWord a x)) ?_
  fin_cases a
  · exact coded_close σ P C B ℓ hs 0 (Pair.first (sectionMap r p J) x)
  · exact coded_close σ P C B ℓ hs 2 (Pair.second (sectionMap r p J) x)
  · exact coded_close σ P C B ℓ hs 1 (Pair.third x)

end LinearTest.Hon.FiniteImage
