import OriginChecks

/-! Specialize the crossed product to indexed paint and the restricted
signal. The direction space, panel law and normalization words are
the reference ones from `Recovery.HonMandatory`. -/

noncomputable section
namespace LinearTest.Hon.Origin
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Panel Lift
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 300000
set_option Elab.async false
set_option linter.unusedSectionVars false

variable {r m M : ℕ} {J U : Type} [Fintype J] [DecidableEq J]
  (b : J → World r m M → Bool) (p : ℕ) [Fact p.Prime]

def scalarRep : BaseRing r p J →+* Module.End (ZMod p) (BitGame.Base (action r m M) J → ZMod p) :=
  let u := (Tag.Bits.realize (ZMod 2) (ZMod p) (action r m M) b).comp
    (tags (Hon.reduce r m) (Equiv.refl J))
  (MonoidAlgebra.lift (ZMod p) (Tags (ChartGroup r) J) _ u).toRingHom

theorem scalarRep_of (g : Tags (ChartGroup r) J) :
    scalarRep b p (MonoidAlgebra.of (ZMod p) _ g) =
      Tag.Bits.realize (ZMod 2) (ZMod p) (action r m M) b
        (tags (Hon.reduce r m) (Equiv.refl J) g) := MonoidAlgebra.lift_of _ g

def matrixRep : TwoRing r p J →+* Entry p (action r m M) J :=
  MatrixRep.matrix (scalarRep b p) Two

def represent : OuterGroup r p J →* Action p (action r m M) J :=
  MatrixRep.block (matrixRep b p) Three

theorem represent_diag (g : Tags (ChartGroup r) J) :
    represent b p (Lift.diagonal r p J g) =
      act p (action r m M) b (tags (Hon.reduce r m) (Equiv.refl J) g) := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  funext a t
  change MatrixRep.matrix (matrixRep b p) Three (Matrix.scalar Three
    (Matrix.scalar Two (MonoidAlgebra.of (ZMod p) _ g))) v a t = _
  rw [MatrixRep.scalar,matrixRep,MatrixRep.scalar,scalarRep_of]
  rfl

theorem represent_root (a : Three) (x : TwoRing r p J) :
    represent b p (Tag.root (next_ne a) x) =
      shear p (action r m M) a (matrixRep b p x) := by
  apply Units.ext
  exact MatrixRep.block_root (matrixRep b p) a x

variable {p} [AddCommGroup U] [Module (ZMod p) U] [Fintype U]
  (D : U →ₗ[ZMod p] TwoRing r p J)

def linearRep : U →ₗ[ZMod p] Entry p (action r m M) J :=
  (MatrixRep.linear p (matrixRep b p)).comp D

theorem coeff_map (a : Three) (h : Coeff p U) :
    matrixRep b p (coeff D a h) = entry (linearRep b D) a h := by
  by_cases ha : a = 0
  · rw [coeff,entry,if_pos ha,if_pos ha]
    rfl
  · rw [coeff,entry,if_neg ha,if_neg ha,MatrixRep.smul,map_one]

theorem group_map (x : Outer r J (Coeff p U)) :
    represent b p (group D x) = outer b (entry (linearRep b D)) x := by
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
    model b (entry (linearRep b D)) (Lift.spell x) =
      inr (represent b p (group D x)) := by
  rw [group_map]
  unfold model
  have he : value (Lift.spell x) = inr (FreeGroup.of x) := by
    rcases x with g|j|⟨a,h⟩|u <;> rfl
  rw [evaluate_eq,he,specialize_letter]

theorem raw_valid (C : Laws D) :
    Valid b (entry (linearRep b D)) (raw D 0 C) := by
  apply valid_raw
  intro w
  rw [rename_eval]
  simp only [spell_eval]
  rw [word_hom,word_hom,w.val.property,map_one,map_one]

theorem full_valid (σ : J → Shape r) (hσ : Invariant b σ)
    (R : Relators r J (Coeff p U)) (C : Laws D) :
    Valid b (entry (linearRep b D)) (full D 0 σ R C) :=
  both_valid _ _ _ _ (system_valid b _ σ hσ R) (raw_valid b D C)

end LinearTest.Hon.Origin
