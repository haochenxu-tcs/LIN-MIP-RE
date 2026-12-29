import LinearTest.ChartBasis
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Elementary shear identities in the integral chart groups. -/
noncomputable section
namespace LinearTest.Levi
open Chart ChartsRecovery Matrix Finset
open scoped Matrix

variable {d r s : ℕ}

abbrev SL (d : ℕ) := SpecialLinearGroup (Fin d) ℤ

def diag (r : ℕ) : SL d →* Block d r where
  toFun M := ⟨0,M,0,0⟩
  map_one' := rfl
  map_mul' g k := by
    change (⟨0,g*k,0,0⟩ : Block d r) = blockMul ⟨0,g,0,0⟩ ⟨0,k,0,0⟩
    simp [blockMul]

def row (r : ℕ) (x : Fin d → ℤ) : Block d r := ⟨x,1,0,0⟩
def col (b : Matrix (Fin d) (Fin r) ℤ) : Block d r := ⟨0,1,b,0⟩
def slot (i : Fin d) (z : Fin r → ℤ) : Matrix (Fin d) (Fin r) ℤ :=
  Matrix.of fun k j => if k = i then z j else 0

theorem row_add (r : ℕ) (x y : Fin d → ℤ) :
    row r (x+y) = row r x * row r y := by
  change _ = blockMul _ _
  simp [blockMul,row,add_comm]

theorem col_add (b c : Matrix (Fin d) (Fin r) ℤ) : col (b+c) = col b * col c := by
  change _ = blockMul _ _
  simp [blockMul,col]

theorem slot_add (i : Fin d) (z t : Fin r → ℤ) : slot i (z+t) = slot i z + slot i t := by
  ext k j
  by_cases h : k = i <;> simp [slot,h]

theorem slot_build (b : Matrix (Fin d) (Fin r) ℤ) : ∑ i, slot i (b i) = b := by
  ext k j
  simp [Matrix.sum_apply,slot]

theorem diag_stable (v : Matrix (Fin r) (Fin s) ℤ) (g : SL d) :
    diag r g ∈ stabilizer d v := by
  rw [mem_stabilizer]
  change (0 : Fin r → ℤ) ᵥ* v = 0 ∧ ∀ i : Fin d, (0 : Fin r → ℤ) ᵥ* v = 0
  simp

theorem row_stable (v : Matrix (Fin r) (Fin s) ℤ) (x : Fin d → ℤ) :
    row r x ∈ stabilizer d v := by
  rw [mem_stabilizer]
  change (0 : Fin r → ℤ) ᵥ* v = 0 ∧ ∀ i : Fin d, (0 : Fin r → ℤ) ᵥ* v = 0
  simp

theorem slot_stable (v : Matrix (Fin r) (Fin s) ℤ) (i : Fin d)
    {z : Fin r → ℤ} (hz : z ᵥ* v = 0) : col (slot i z) ∈ stabilizer d v := by
  rw [mem_stabilizer]
  refine ⟨by simp [col],fun j => ?_⟩
  by_cases h : j = i
  · have h' : (slot i z) j = z := funext fun k => by simp [slot,h]
    change (slot i z) j ᵥ* v = 0
    rwa [h']
  have h' : (slot i z) j = 0 := funext fun k => by simp [slot,h]
  change (slot i z) j ᵥ* v = 0
  rw [h',zero_vecMul]

def shear {i j : Fin d} (h : i ≠ j) (c : ℤ) : SL d :=
  ⟨transvection i j c,det_transvection_of_ne i j h c⟩

theorem shear_row (r : ℕ) {i j : Fin d} (h : i ≠ j) (c : ℤ) :
    row r (axis i) * diag r (shear h c) =
      diag r (shear h c) * row r (axis i) * row r (c • axis j) := by
  have e : axis i ᵥ* (shear h c).val = c • axis j + axis i := by
    rw [axis,Matrix.single_vecMul]
    funext k
    by_cases hk : k = j <;> by_cases hi : i = k <;>
      simp [shear,transvection,axis,one_apply,Pi.single_apply,hk,hi,h,Ne.symm h,
        stdBasisMatrix,Ne.symm,eq_comm,add_comm]
  change blockMul _ _ = blockMul (blockMul _ _) _
  apply Block.ext <;> simp [blockMul,row,diag,e]

theorem shear_col {i j : Fin d} (h : i ≠ j) (c : ℤ) (z : Fin r → ℤ) :
    diag r (shear h c) * col (slot j z) =
      col (slot i (c • z)) * (col (slot j z) * diag r (shear h c)) := by
  have e : (shear h c).val * slot j z = slot i (c • z) + slot j z := by
    change transvection i j c * slot j z = _
    ext a b
    rw [transvection,Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_apply]
    by_cases ha : a = i <;> simp [slot,ha,stdBasisMatrix,add_comm]
    exact fun hi => (ha hi.symm).elim
  change blockMul _ _ = blockMul _ (blockMul _ _)
  apply Block.ext <;> simp [blockMul,col,diag,e]

theorem make_center (i : Fin d) (z : Fin r → ℤ) :
    row r (axis i) * col (slot i z) = col (slot i z) * row r (axis i) * translation d z := by
  have e : axis i ᵥ* slot i z = z := by
    rw [axis,Matrix.single_vecMul]
    funext k
    simp [slot]
  change blockMul _ _ = blockMul (blockMul _ _) _
  apply Block.ext <;> simp [blockMul,col,row,translation,e]

theorem factor (g : Block d r) :
    g = col g.B * diag r g.S * row r g.A * translation d g.Z := by
  change _ = blockMul (blockMul (blockMul _ _) _) _
  apply Block.ext <;> simp [blockMul,col,row,diag,translation]

end LinearTest.Levi
