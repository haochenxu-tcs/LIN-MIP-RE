import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.OrderOfElement

/-!
# Parabolic tag multiplication (P 1.2 and 2.2, E §6)

Calculations take place in the ambient group with arbitrary invertible
middle block, so they apply upon restriction to every middle subgroup.
Matrix entries need not commute.
-/
noncomputable section
namespace LinearTest.Tag
open Matrix
open scoped Matrix

@[ext]
structure Block (R D : Type) [Ring R] [Fintype D] [DecidableEq D] where
  a : D → R
  s : (Matrix D D R)ˣ
  b : D → R
  z : R

namespace Block
variable {R D : Type} [Ring R] [Fintype D] [DecidableEq D]

def prod (t v : Block R D) : Block R D :=
  ⟨v.a + t.a ᵥ* v.s.val, t.s * v.s, t.b + t.s.val *ᵥ v.b,
    t.z + v.z + t.a ⬝ᵥ v.b⟩

def opposite (t : Block R D) : Block R D :=
  ⟨-(t.a ᵥ* (t.s⁻¹).val), t.s⁻¹, -((t.s⁻¹).val *ᵥ t.b), -(t.z - t.a ᵥ* (t.s⁻¹).val ⬝ᵥ t.b)⟩

set_option maxHeartbeats 1000000 in
instance : Group (Block R D) where
  mul := prod
  one := ⟨0,1,0,0⟩
  inv := opposite
  one_mul x := by
    change prod ⟨0,1,0,0⟩ x = x
    apply Block.ext <;> simp [prod]
  mul_one x := by
    change prod x ⟨0,1,0,0⟩ = x
    apply Block.ext <;> simp [prod]
  mul_assoc x y z := by
    change prod (prod x y) z = prod x (prod y z)
    apply Block.ext
    · simp [prod, add_vecMul, vecMul_vecMul, add_assoc]
    · exact mul_assoc ..
    · simp [prod, mulVec_add, mulVec_mulVec, add_assoc]
    · simp only [prod, add_dotProduct, dotProduct_add, dotProduct_mulVec]
      abel
  inv_mul_cancel x := by
    change prod (opposite x) x = ⟨0,1,0,0⟩
    apply Block.ext
    · change x.a + (-(x.a ᵥ* (x.s⁻¹).val)) ᵥ* x.s.val = 0
      rw [neg_vecMul, vecMul_vecMul, Units.inv_mul, vecMul_one, add_neg_cancel]
    · exact inv_mul_cancel _
    · exact neg_add_cancel _
    · simp only [prod, opposite, neg_dotProduct]
      abel

theorem product (t v : Block R D) : t * v =
    ⟨v.a + t.a ᵥ* v.s.val, t.s * v.s, t.b + t.s.val *ᵥ v.b,
      t.z + v.z + t.a ⬝ᵥ v.b⟩ := rfl

def row (a : D → R) : Block R D := ⟨a,1,0,0⟩
def col (b : D → R) : Block R D := ⟨0,1,b,0⟩
def center (z : R) : Block R D := ⟨0,1,0,z⟩

theorem center_mul (x y : R) :
    center (D := D) x * center y = center (x + y) := by
  simp [product, center]

theorem central (z : R) (t : Block R D) : center z * t = t * center z := by
  simp [product, center, add_comm]

theorem row_col (a b : D → R) :
    row a * col b * (row a)⁻¹ * (col b)⁻¹ = center (a ⬝ᵥ b) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  simp [product,row,col,center]

theorem center_commutator (i : D) (z : R) :
    let u := row (Pi.single i (1 : R))
    let v := col (Pi.single i z)
    u * v * u⁻¹ * v⁻¹ = center z := by
  simp [row_col, single_dotProduct]

def middle : Block R D →* (Matrix D D R)ˣ where
  toFun t := t.s
  map_one' := rfl
  map_mul' _ _ := rfl

def withMiddle (S : Subgroup (Matrix D D R)ˣ) : Subgroup (Block R D) := S.comap middle

theorem center_mem (S : Subgroup (Matrix D D R)ˣ) (z : R) : center z ∈ withMiddle S :=
  S.one_mem

def move (t : Block R D) (u : D → R) : D → R := t.a + u ᵥ* t.s.val
def increment (t : Block R D) (u : D → R) : R := t.z + u ⬝ᵥ t.b

theorem move_one (u : D → R) : (1 : Block R D).move u = u := by
  change 0 + u ᵥ* (1 : Matrix D D R) = u
  simp

theorem increment_one (u : D → R) : (1 : Block R D).increment u = 0 := by
  change (0 : R) + u ⬝ᵥ (0 : D → R) = 0
  simp

theorem move_mul (t v : Block R D) (u : D → R) : (t*v).move u = v.move (t.move u) := by
  simp [product,move,add_vecMul,vecMul_vecMul,add_assoc]

theorem increment_mul (t v : Block R D) (u : D → R) :
    (t*v).increment u = t.increment u + v.increment (t.move u) := by
  simp only [product,move,increment,dotProduct_add,add_dotProduct,dotProduct_mulVec]
  abel

theorem move_center (z : R) (u : D → R) : (center z).move u = u := by
  simp [move, center]

theorem increment_center (z : R) (u : D → R) : (center z).increment u = z := by
  simp [increment,center]

theorem center_inv (z : R) : (center z : Block R D)⁻¹ = center (-z) := by
  apply inv_eq_of_mul_eq_one_right
  rw [center_mul,add_neg_cancel]
  rfl

def right (t : Block R D) (u : (D → R) × R) : (D → R) × R :=
  (t.move u.1, u.2 + t.increment u.1)

theorem right_mul (t v : Block R D) (u : (D → R) × R) :
    (t * v).right u = v.right (t.right u) := by
  simp [right, move_mul, increment_mul, add_assoc]

def scale (x : R) (t : Block R D) : Block R D :=
  ⟨t.a,t.s,fun i => t.b i * x,t.z * x⟩

theorem scale_mul (x : R) (t v : Block R D) :
    scale x (t*v) = scale x t * scale x v := by
  rw [product, product]
  apply Block.ext
  · rfl
  · rfl
  · funext j
    simp [scale,mulVec,dotProduct,add_mul,Finset.sum_mul,mul_assoc]
  · simp [scale,dotProduct,add_mul,Finset.sum_mul,mul_assoc]

theorem scale_scale (x y : R) (t : Block R D) :
    scale x (scale y t) = scale (y*x) t := by
  simp [scale,mul_assoc]

theorem scale_one (t : Block R D) : scale 1 t = t := by
  simp [scale]

theorem increment_scale (x : R) (t : Block R D) (u : D → R) :
    (scale x t).increment u = t.increment u * x := by
  simp [scale,increment,dotProduct,Finset.sum_mul,mul_assoc,add_mul]

variable {F : Type} [Group F] (i : F →* R)

def action : F →* MulAut (Block R D) where
  toFun g := {
    toFun := scale (i g⁻¹)
    invFun := scale (i g)
    left_inv := fun t => by rw [scale_scale, ← map_mul, inv_mul_cancel, map_one, scale_one]
    right_inv := fun t => by rw [scale_scale, ← map_mul, mul_inv_cancel, map_one, scale_one]
    map_mul' := scale_mul _ }
  map_one' := by
    ext1 t
    change scale (i ((1 : F)⁻¹)) t = t
    rw [inv_one,map_one,scale_one]
  map_mul' := by
    intro g h
    ext1 t
    change scale (i (g*h)⁻¹) t = scale (i g⁻¹) (scale (i h⁻¹) t)
    rw [scale_scale,_root_.mul_inv_rev,map_mul]

theorem action_center (g : F) (z : R) :
    action (D := D) i g (center z) = center (z * i g⁻¹) := by
  change scale (i g⁻¹) (center z) = _
  simp [scale,center]
  rfl

theorem action_mem (S : Subgroup (Matrix D D R)ˣ) (g : F) (t : Block R D) :
    action i g t ∈ withMiddle S ↔ t ∈ withMiddle S := Iff.rfl

end Block
end LinearTest.Tag
