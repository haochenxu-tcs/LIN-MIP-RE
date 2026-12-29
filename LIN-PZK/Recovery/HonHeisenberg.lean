import Recovery.HonPanel
import LinearTest.StarCore

/-! # Finite Heisenberg models for all three panels
The two large stars use opposite orders of the scalar and vector roots.
The central coordinate is changed by the bilinear term when the two
roots are exchanged. This makes the row and line translations agree
on the common slots.
-/
noncomputable section
namespace LinearTest.Hon.Panel
open BitGame
open scoped Classical
set_option maxHeartbeats 230000

@[ext] structure Pair (p : ℕ) (V : Type) where
  x : V
  y : ZMod p
  z : V


variable {p : ℕ} [Fact p.Prime] {U V : Type}
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup U] [Module (ZMod p) U]

namespace Pair

instance : Group (Pair p V) where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.y • b.x⟩
  one := ⟨0,0,0⟩
  inv a := ⟨-a.x,-a.y, a.y • a.x - a.z⟩
  one_mul a := by
    apply Pair.ext (zero_add a.x) (zero_add a.y)
    change 0+a.z+(0:ZMod p) • a.x = _
    simp
  mul_one a := by
    apply Pair.ext (add_zero a.x) (add_zero a.y)
    change a.z+0+a.y • (0:V) = _
    simp
  mul_assoc a b c := by
    apply Pair.ext (add_assoc a.x b.x c.x) (add_assoc a.y b.y c.y)
    change a.z+b.z+a.y • b.x+c.z+(a.y+b.y) • c.x =
      a.z+(b.z+c.z+b.y • c.x)+a.y • (b.x+c.x)
    rw [add_smul,smul_add]
    abel
  inv_mul_cancel a := by
    apply Pair.ext (neg_add_cancel a.x) (neg_add_cancel a.y)
    change a.y • a.x - a.z + a.z + (-a.y) • a.x = 0
    simp

def regular : Star.W V p ≃ Pair p V where
  toFun a := ⟨a.1,a.2.1,a.2.2⟩
  invFun a := (a.x,a.y,a.z)
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype V] : Fintype (Pair p V) := Fintype.ofEquiv _ regular

def row (u : V) : Pair p V := ⟨u,0,0⟩
def line (b : ZMod p) : Pair p V := ⟨0,b,0⟩

theorem rows (u : V) (w : Star.W V p) :
    regular (Star.row u w) = row u * regular w := by
  change (⟨w.1+u,w.2.1,w.2.2⟩ : Pair p V) =
    ⟨u+w.1,0+w.2.1,0+w.2.2+(0:ZMod p) • w.1⟩
  simp [add_comm]

theorem lines (b : ZMod p) (w : Star.W V p) :
    regular (Star.line b w) = line b * regular w := by
  change (⟨w.1,w.2.1+b,w.2.2+b • w.1⟩ : Pair p V) =
    ⟨0+w.1,b+w.2.1,0+w.2.2+b • w.1⟩
  simp [add_comm]

variable (ι : V →ₗ[ZMod p] U)

def first (a : Pair p V) : Coord p U :=
  ((ι a.x,0),(0,a.y),(ι (a.y • a.x - a.z),0))
def second (a : Pair p V) : Coord p U :=
  ((0,a.y),(ι a.x,0),(ι a.z,0))
def third (a : Pair p (ZMod p)) : Coord p U :=
  ((0,a.x),(0,a.y),(0,a.y*a.x - a.z))

theorem first_mul (a b : Pair p V) :
    first ι (a*b) = Panel.mul 0 (first ι a) (first ι b) := by
  change first ι ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.y • b.x⟩ = _
  have h : BitGame.next 0 ≠ 0 := by decide
  simp [first,Panel.mul,cross,h,add_smul,smul_add]
  abel

theorem second_mul (a b : Pair p V) :
    second ι (a*b) = Panel.mul 2 (second ι a) (second ι b) := by
  change second ι ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.y • b.x⟩ = _
  have h : BitGame.next 2 = 0 := by decide
  simp [second,Panel.mul,cross,h]

theorem third_mul (a b : Pair p (ZMod p)) :
    third (U:=U) (a*b) = Panel.mul 1 (third a) (third b) := by
  change third (U:=U) ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.y • b.x⟩ = _
  have h : BitGame.next 1 ≠ 0 := by decide
  have h' : (1 : Three) ≠ 0 := by decide
  simp [third,Panel.mul,cross,h,h']
  ring

end Pair
end LinearTest.Hon.Panel
