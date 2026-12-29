import Recovery.HonAlphabet
import Recovery.HonGeneration
import Recovery.HonMatrix
import Recovery.HonPanel

/-! # The six-dimensional outer matrices over the crossed product -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace LinearTest.Hon.Lift
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Panel
open scoped Classical

abbrev BaseRing (r p : ℕ) (J : Type) := MonoidAlgebra (ZMod p) (Tags (ChartGroup r) J)
abbrev TwoRing (r p : ℕ) (J : Type) := Matrix Two Two (BaseRing r p J)
abbrev OuterGroup (r p : ℕ) (J : Type) := (Matrix Three Three (TwoRing r p J))ˣ

def diagonal (r p : ℕ) (J : Type) :
    Tags (ChartGroup r) J →* OuterGroup r p J :=
  (Units.map (Matrix.scalar Three).toMonoidHom).comp
    ((Units.map (Matrix.scalar Two).toMonoidHom).comp
      (MonoidAlgebra.of (ZMod p) (Tags (ChartGroup r) J)).toHomUnits)

variable {r k p : ℕ} [Fact p.Prime] {O J U : Type} [Fintype J]
  [AddCommGroup U] [Module (ZMod p) U]

def coeff (D : U →ₗ[ZMod p] TwoRing r p J) (i : Three)
    (a : Coeff p U) : TwoRing r p J :=
  if i = 0 then D a.1 else a.2 • (1 : TwoRing r p J)

def group (D : U →ₗ[ZMod p] TwoRing r p J) : Outer r J (Coeff p U) → OuterGroup r p J
  | .inl g => diagonal r p J (inr (ground r g,1))
  | .inr (.inl j) => diagonal r p J (inl (Tag.Bits.originalMark (ZMod 2) _ Three j))
  | .inr (.inr (.inl (a,h))) => Tag.root (next_ne a) (coeff D a h)
  | .inr (.inr (.inr u)) => diagonal r p J (inr (1,u.val))

end LinearTest.Hon.Lift
