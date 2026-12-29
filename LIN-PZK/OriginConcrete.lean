import OriginLift
noncomputable section
namespace LinearTest.Hon.Origin
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Panel Lift
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 100000
set_option Elab.async false
set_option linter.unusedSectionVars false

variable {r m M : ℕ} {J U : Type} [Fintype J] [dj : DecidableEq J]
  (b : J → World r m M → Bool) {p : ℕ} [Fact p.Prime]

theorem concrete_valid (σ : J → Shape r) (hσ : Invariant b σ)
    (R : Relators r J (Generate.H r p J)) (C : Laws (Generate.directionMap r p J)) :
    Valid b (entry (linearRep b (Generate.directionMap r p J))) (Generate.concrete 0 p σ R C) := by
  unfold Generate.concrete
  exact full_valid (U:=Generate.Space r p J) b (Generate.directionMap r p J) σ hσ R _

end LinearTest.Hon.Origin
