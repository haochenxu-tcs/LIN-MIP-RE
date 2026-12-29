import LinearTest.TestLimit
import LinearTest.Frame
import LinearTest.ReflectTable
import LinearTest.AtomLimits

/-! # Choice of atomic coordinates for the very same tracial strategy

The basis and ranks in this module are arguments, not an asserted
description of a relative commutant. No limit passage uses continuity
of matrix rank. -/
noncomputable section
namespace LinearTest.Test
open Atom Words Finset Filter Parity
open scoped Classical BigOperators Topology Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {p : ℕ} {t : ℕ} (R : ReflectSL.Native I p) (E : R.n ≃ Pt r) (V : U r)

def inBasis (i : I) : U r :=
  letI := R.finite
  letI := R.decEq
  Frame.map E V (ReflectSL.unitary R i)

omit [Fintype A] [DecidableEq A] in
theorem nonempty (R : ReflectSL.Native I p) (E : R.n ≃ Pt r) : Nonempty (Pt r) := by
  letI := R.finite
  exact Nonempty.map E (Fintype.card_pos_iff.mp R.positive)

theorem basis_average [Fact p.Prime] (y : I) (w : Bits t → Test I) :
    average (inBasis R E V) p y w = ReflectSL.error R (fun z => compile p y (w z)) := by
  letI := R.finite
  letI := R.decEq
  unfold average ReflectSL.error
  apply expect_congr rfl
  intro z _
  unfold inBasis
  rw [Frame.move,← map_one (Frame.map E V),Frame.dist_map]

theorem basis_period (y : I) :
    HS.dist₂ (inBasis R E V y ^ p) 1 = ReflectSL.periodError R y := by
  letI := R.finite
  letI := R.decEq
  unfold inBasis
  rw [← map_pow,← map_one (Frame.map E V),Frame.dist_map]
  rfl

def original (W : U r) : R.Mat :=
  letI := R.finite
  letI := R.decEq
  (Frame.map E V).symm W

theorem basis_error (y : I) (W : U r) :
    ReflectSL.phaseError R y (original R E V W) = HS.dist₂ (inBasis R E V y) W := by
  letI := R.finite
  letI := R.decEq
  unfold ReflectSL.phaseError original inBasis
  rw [← Frame.dist_map E V (ReflectSL.unitary R y),MulEquiv.apply_symm_apply]

theorem basis_mass [NeZero p] (f : A → ZMod p) :
    R.mass (original R E V (phase (liftColor r f))) = Atom.failure (liftColor r f) := by
  letI := R.finite
  letI := R.decEq
  unfold WordGame.Native.mass original Atom.failure
  rw [Frame.rank_symm,phase_mass,Fintype.card_congr E]

end LinearTest.Test
