import Recovery.TimeMatrix
import LinearTest.DrawBits

/-! # The external single-shot sampler in the finite-state scan model

A run reads nine independent fair bits per column. The isomorphism below
matches these positions to the flat random tape in Draw.draw. The machine
does not retry a failed sample. It reports failure explicitly.
-/
namespace LinearTest.Time
open Parity
open scoped Classical

variable {m : ℕ}

/-- The numerical meaning of the scan programs agrees with the encoded
residue, bit for bit, for every width and every word. -/
theorem num_address (x : Digits m) : num x = Draw.address m x := by
  obtain ⟨b,h⟩ := (Draw.address m).surjective (num x)
  have hb : b = x := by
    funext k
    rw [← Draw.address_bit b k,h,num_val,read_bit]
  exact h.symm.trans (congrArg (Draw.address m) hb)

theorem odd_unit (hm : 0 < m) (x : Digits m) : IsUnit (num x) ↔ low x = true := by
  rw [Draw.unit_mod_two hm,num,map_natCast,isUnit_iff_ne_zero,ne_eq,← ZMod.val_eq_zero,
    ZMod.val_natCast,← low_value]
  cases low x <;> decide

def lanes (m : ℕ) : Bits (9*m) ≃ Bus Cell m where
  toFun b k i j := b (Draw.index m ((i,j),k))
  invFun x a :=
    let ijk := (Draw.index m).symm a
    x ijk.2 ijk.1.1 ijk.1.2
  left_inv b := by
    funext a
    simp
  right_inv x := by
    funext k i j
    simp

theorem matrix_lanes (b : Bits (9*m)) : matrix (lanes m b) = Draw.digits b := by
  ext i j
  exact num_address _

namespace Program
variable {A : Type} [Finite A]

theorem normalized_ok (p : Program A Cell) (x : Bus A m) (hm : 0 < m)
    (hu : IsUnit (matrix (p.eval m x)).det) :
    matrix (p.normalized.eval m x) = (Draw.normalize ⟨matrix (p.eval m x),hu⟩).val := by
  have ht : low (p.determinant.eval m x) = true := by
    apply (odd_unit hm _).mp
    change IsUnit (p.determinant.run x)
    rw [run_det]
    exact hu
  have h : hu.unit.val * p.determinant.inverse.run x = 1 := by
    change (matrix (p.eval m x)).det * p.determinant.inverse.run x = 1
    rw [← run_det]
    exact run_inverse _ _ ht
  have he : p.determinant.inverse.run x = (hu.unit⁻¹).val := by
    calc
      _ = ((hu.unit⁻¹).val * hu.unit.val) * p.determinant.inverse.run x := by
        rw [show (hu.unit⁻¹).val * hu.unit.val = 1 from hu.unit.inv_val,one_mul]
      _ = _ := by rw [mul_assoc,h,mul_one]
  ext i j
  rw [eval_normalized,he]
  exact (Draw.scale_apply hu.unit⁻¹ (matrix (p.eval m x)) i j).symm

def sampler (p : Program A Cell) := p.determinant.parityBit.both p.normalized

/-- Reading the result as an optional matrix uses the success flag
in the first column. The other columns carry the same flag. -/
def reported (x : Bus (Bool × Cell) m) : Option (Mat m) :=
  if low (fun i => (x i).1) then some (matrix (fun i => (x i).2)) else none

theorem sample_ok (p : Program A Cell) (x : Bus A m) (hm : 0 < m) :
    reported (p.sampler.eval m x) =
      (Draw.sample (matrix (p.eval m x))).map (fun g => g.val) := by
  change (if low (p.determinant.parityBit.eval m x) then
      some (matrix (p.normalized.eval m x)) else none) = _
  have hg : IsUnit (matrix (p.eval m x)).det ↔ low (p.determinant.eval m x) = true := by
    rw [← run_det]
    exact odd_unit hm _
  rw [eval_parityBit,show low (fun _ : Fin m => low (p.determinant.eval m x)) =
      low (p.determinant.eval m x) by rw [low,dif_pos hm],Draw.sample]
  by_cases h : IsUnit (matrix (p.eval m x)).det
  · rw [if_pos (hg.mp h),dif_pos h,normalized_ok p x hm h]; rfl
  · rw [if_neg (mt hg.mpr h),dif_neg h]; rfl

end Program

def drawProgram : Program Cell (Bool × Cell) := Program.sampler (.table id)

theorem draw_degree : drawProgram.degree = 3 := by rfl

theorem draw_time (m : ℕ) : drawProgram.time m ≤ drawProgram.coeff*(m+1)^3 := by
  rw [← draw_degree]
  exact drawProgram.polynomial m

theorem draw_result (hm : 0 < m) (b : Bits (9*m)) :
    Program.reported (drawProgram.eval m (lanes m b)) =
      (Draw.draw b).map (fun g => g.val) := by
  rw [drawProgram,Program.sample_ok _ _ hm,Draw.draw,← matrix_lanes]
  rfl

end LinearTest.Time
