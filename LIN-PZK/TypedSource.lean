import SharpGames
import ConvertBlock
import TapeRecordsCost

/-!
## Typed rows as a source for the five-share transformation

We use equality scans instead of an ordering of the variable alphabet.
In particular the noncanonical numbering used internally by the matrix
proof need never be computed.
-/
noncomputable section
namespace PZK.Input.Index
open LinearTest LinearTest.Parity LinearTest.Game Nat.Partrec Transducer
open scoped Classical
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 225000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete

namespace Block
variable {H : Type} [Fintype H] {p L s : ℕ} [Fact p.Prime] (D : Block H p L s)


def tape (w : Instance) := D.compressed w + TestCost.extra p (width*101) (IndexedTape.Plan.length p L)

abbrev row (w : Instance) :=
  Convert.rowType p (D.compressed w) (width*101) (IndexedTape.Plan.length p L)
abbrev column (w : Instance) :=
  Convert.columnType (Symbols H) p (D.compressed w) (width*101) (IndexedTape.Plan.length p L)

theorem tape_eq (w : Instance) : D.tape w = (D.suite.parity p w).tape :=
  (TestResample.tape p _ _ (D.suite.v w) none).symm

def localGame (w : Instance) : LCS := (D.models w).game

theorem localWidth (w : Instance) : ArityFour (D.localGame w) := (D.models w).four

def coupling (w : Instance) : SameDraw (D.localGame w) (D.suite.parity p w) PUnit PUnit :=
  (D.models w).sameDraw

end Block

namespace Parameters
variable (P : Parameters) (c : Code)

def typed : Source P c where
  family x := P.fixed.localGame (instanceOfCode c x)
  same x := P.fixed.coupling (instanceOfCode c x)
  width x := P.fixed.localWidth (instanceOfCode c x)
  length x := P.fixed.tape_eq (instanceOfCode c x)

def tape (x : Word) := P.fixed.tape (instanceOfCode c x)
abbrev row (x : Word) := P.fixed.row (instanceOfCode c x)
abbrev column (x : Word) := P.fixed.column (instanceOfCode c x)

def emitted (x : Word) : Bits (P.tape c x) → TapeRecord (P.row c x) (P.column c x) :=
  P.fixed.records (instanceOfCode c x)

theorem emitted_tape (x : Word) : ((P.typed c).output x).tape = P.tape c x + 8 := rfl

theorem linear_count : ∃ K : ℕ, ∀ x : Word, 2^(P.tape c x+8) ≤ K*(x.length+1) :=
  (P.typed c).size.polynomial

theorem count_bounded : Binary.Bounded (fun x => 2^(P.tape c x)) := by
  obtain ⟨K,h⟩ := P.linear_count c
  refine ⟨K,1,fun x => ?_⟩
  rw [pow_one]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)).trans (h x)

theorem public_bound : ∃ D : ℝ, ∀ x : Word, 2 ≤ x.length →
    ((P.tape c x + 10 : ℕ) : ℝ) ≤ sharp x.length + D := by
  obtain ⟨D,hD⟩ := (P.typed c).size.length
  refine ⟨D,fun x hx => ?_⟩
  exact (Nat.cast_le.mpr (le_max_right _ _)).trans (hD x hx)

def tables :
    ∀ x, TapeRecord.Models (P.emitted c x) (P.family c x) :=
  fun x => P.fixed.models (instanceOfCode c x)

end Parameters
end PZK.Input.Index
