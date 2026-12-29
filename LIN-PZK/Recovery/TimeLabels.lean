import Recovery.TimeDraw
import LinearTest.DrawGenerators

/-! # External generator labels and cyclic powers, with their binary encodings -/
namespace LinearTest.Time
open Matrix Parity
variable {m : ℕ}

/-- The external four-bit index is read from its bits, without accessing
an inverse of a noncomputably defined equivalence. -/
def selector (b : Bits 4) : Fin 16 := ⟨read b,read_lt b⟩

theorem selector_eq (b : Bits 4) : selector b = Flat.bitsEquiv 4 b := by
  apply Fin.ext
  change read b = _
  have h : ((num b).val : ℕ) = (Flat.bitsEquiv 4 b).val := by
    rw [num_address]
    exact ZMod.val_cast_of_lt (Flat.bitsEquiv 4 b).isLt
  exact (num_val b).symm.trans h

namespace Program
variable {A : Type} [Finite A]

def elementary (i j : Fin 3) (p : Program A Bool) : Program A Cell :=
  bundle fun a b =>
    plus (if a = b then unitWord else zeros) (if i = a ∧ j = b then p else zeros)

theorem elementary_ok (i j : Fin 3) (p : Program A Bool) (x : Bus A m) :
    matrix ((elementary i j p).eval m x) = Matrix.transvection i j (p.run x) := by
  ext a b
  rw [elementary,eval_bundle,run_plus,transvection,Matrix.add_apply,Matrix.one_apply]
  simp only [stdBasisMatrix,Matrix.of_apply]
  congr 1
  · split <;> simp only [run_unit,run_zeros]
  · split <;> simp only [run_zeros]

def cyclic (p : Program A Bool) := elementary 0 1 p

theorem cyclic_ok (p : Program A Bool) (x : Bus A m) :
    matrix (p.cyclic.eval m x) = (Draw.offset (p.run x)).val :=
  elementary_ok _ _ _ _

theorem power_ok (b : Digits m) :
    matrix ((cyclic (.table id)).eval m b) =
      (Draw.generator m ^ (Flat.bitsEquiv m b).val).val := by
  rw [cyclic_ok,Draw.generator_pow]
  change (Draw.offset (num b)).val = _
  rw [num_address]
  rfl

def signedUnit (k : Fin 16) : Program A Bool :=
  if k.val < 8 then unitWord else unitWord.minus

theorem signedUnit_ok (k : Fin 16) (x : Bus A m) :
    run (signedUnit k) x = (Draw.sign k : R m) := by
  by_cases h : k.val < 8 <;> simp [signedUnit,h,Draw.sign,run_minus,run_unit]

def anchorLabel (b : Bits 4) : Program A Cell :=
  let k := selector b
  elementary (Draw.indices k).1 (Draw.indices k).2 (signedUnit k)

theorem anchor_ok (b : Bits 4) (x : Bus A m) :
    matrix ((anchorLabel b).eval m x) = (Draw.reduction m (Draw.choose b)).val := by
  simp only [anchorLabel,selector_eq,elementary_ok,signedUnit_ok]
  let k := Flat.bitsEquiv 4 b
  let f := Int.castRingHom (R m)
  change Matrix.transvection (Draw.indices k).1 (Draw.indices k).2 (f (Draw.sign k)) =
    f.mapMatrix (Matrix.transvection (Draw.indices k).1 (Draw.indices k).2 (Draw.sign k))
  rw [transvection,transvection,map_add,map_one,RingHom.mapMatrix_apply,map_stdBasisMatrix]

end Program
end LinearTest.Time
