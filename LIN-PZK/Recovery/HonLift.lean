import Recovery.HonCrossed
import Recovery.HonReindex
import Recovery.HonMatrix
import Recovery.HonLaws

/-! # From the integral chart to the concrete action of the finite table

A single homomorphism specializes the chart, changes the group algebra
over the binary field, and reindexes the copies of the bit tag. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon.Lift
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open scoped Classical

variable {J : Type}

variable {r k : ℕ} {O : Type} [Fintype J]
  (B : Family r k O J) (i : ℕ) (V : O → Shape r)
  (M p : ℕ) [Fact p.Prime] (f : (B.plan i).HonestTable V M)

abbrev OneSpace (P : Plan r k O) (M p : ℕ) :=
  BitGame.Base (action r P.m M) P.J → ZMod p

def scalarRep : BaseRing r p J →+* Module.End (ZMod p) (OneSpace (B.plan i) M p) :=
  let u := (Tag.Bits.realize (ZMod 2) (ZMod p) (action r (B.plan i).m M)
    ((B.plan i).paint V M f)).comp (tags (Hon.reduce r (B.plan i).m) (B.e i))
  (MonoidAlgebra.lift (ZMod p) (Tags (ChartGroup r) J) _ u).toRingHom

theorem scalarRep_of (g : Tags (ChartGroup r) J) :
    scalarRep B i V M p f (MonoidAlgebra.of (ZMod p) _ g) =
      Tag.Bits.realize (ZMod 2) (ZMod p) (action r (B.plan i).m M)
        ((B.plan i).paint V M f) (tags (Hon.reduce r (B.plan i).m) (B.e i) g) :=
  MonoidAlgebra.lift_of _ g

def matrixRep : TwoRing r p J →+* Ent (B.plan i) M p :=
  MatrixRep.matrix (scalarRep B i V M p f) Two

def represent : OuterGroup r p J →* Act (B.plan i) M p :=
  MatrixRep.block (matrixRep B i V M p f) Three

theorem represent_diag (g : Tags (ChartGroup r) J) :
    represent B i V M p f (diagonal r p J g) =
      act p (action r (B.plan i).m M) ((B.plan i).paint V M f)
        (tags (Hon.reduce r (B.plan i).m) (B.e i) g) := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  funext a t
  change MatrixRep.matrix (matrixRep B i V M p f) Three (Matrix.scalar Three
    (Matrix.scalar Two (MonoidAlgebra.of (ZMod p) _ g))) v a t = _
  rw [MatrixRep.scalar,matrixRep,MatrixRep.scalar,scalarRep_of]
  rfl

theorem represent_root (a : Three) (x : TwoRing r p J) :
    represent B i V M p f (Tag.root (next_ne a) x) =
      shear p (action r (B.plan i).m M) a (matrixRep B i V M p f x) := by
  apply Units.ext
  exact MatrixRep.block_root (matrixRep B i V M p f) a x

end LinearTest.Hon.Lift
