import Recovery.HonLift
import Recovery.HonPanelTests

/-! # Universal outer-matrix words, including chart actions on the roots

The concrete outer alphabet is evaluated over the group algebra of
the binary tag semidirect the whole integral chart. This crossed product
lets one check mixed chart and root words by a single matrix equality.
All finite lists of such equalities have perfect honest realizations.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon.Lift
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Panel
open scoped Classical

variable {r k p : ℕ} [Fact p.Prime] {O J U : Type} [Fintype J]
  [AddCommGroup U] [Module (ZMod p) U]

def spell : Outer r J (Coeff p U) → Native r J (Coeff p U)
  | .inl g => chartName g
  | .inr (.inl j) => bitName j
  | .inr (.inr (.inl (a,h))) => rootName a h
  | .inr (.inr (.inr u)) => extName u

variable [Fintype U]
  (B : Family r k O J) (i : ℕ) (V : O → Shape r)
  (M : ℕ) (f : (B.plan i).HonestTable V M) (D : U →ₗ[ZMod p] TwoRing r p J)

def linearRep : U →ₗ[ZMod p] Ent (B.plan i) M p :=
  (MatrixRep.linear p (matrixRep B i V M p f)).comp D

theorem coeff_map (a : Three) (h : Coeff p U) :
    matrixRep B i V M p f (coeff D a h) = entry (linearRep B i V M f D) a h := by
  by_cases ha : a = 0
  · rw [coeff,entry,if_pos ha,if_pos ha]
    rfl
  · rw [coeff,entry,if_neg ha,if_neg ha,MatrixRep.smul,map_one]

theorem group_map (x : Outer r J (Coeff p U)) :
    represent B i V M p f (group D x) = outer B i V M p f (entry (linearRep B i V M f D)) x := by
  rcases x with g|j|⟨a,h⟩|u
  · rw [group,represent_diag,tags_inr]
    change act _ _ _ (inr (Hon.reduce _ _ (motion (.inl g)))) = _
    rw [reduce_chart]
    rfl
  · rw [group,represent_diag,tags_bit]
    rfl
  · rw [group,represent_root,coeff_map]
    rfl
  · rw [group,represent_diag,tags_inr]
    change act _ _ _ (inr ((1 : Chart.Block 3 r),reduction _ u.val)) = _
    rfl

theorem spell_eval (x : Outer r J (Coeff p U)) :
    model B i V M p f (entry (linearRep B i V M f D)) (spell x) =
      inr (represent B i V M p f (group D x)) := by
  rw [group_map]
  unfold model
  have he : value (spell x) = inr (FreeGroup.of x) := by
    rcases x with g|j|⟨a,h⟩|u <;> rfl
  rw [evaluate_eq,he,specialize_letter]

abbrev Laws (D : U →ₗ[ZMod p] TwoRing r p J) :=
  Finset {w : W (Outer r J (Coeff p U)) // word (Atom.orient (group D)) w = 1}

def raw (k : ℕ) (C : Laws D) : System r k J (Coeff p U) :=
  rawList k fun w : ↥C => rename spell w.val.val

theorem raw_valid (C : Laws D) :
    (raw D k C).Valid B i V M p f (entry (linearRep B i V M f D)) := by
  apply valid_raw
  intro w
  rw [rename_eval]
  simp only [spell_eval]
  rw [word_hom,word_hom,w.val.property,map_one,map_one]

def full (k : ℕ) (σ : J → Shape r) (R : Relators r J (Coeff p U)) (C : Laws D) :
    System r k J (Coeff p U) :=
  both (Panel.system k p σ U R) (raw D k C)

end LinearTest.Hon.Lift
