import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Drawing an external matrix (P §6)
The determinant-one part of an invertible matrix is obtained by scaling
the first row. We keep the determinant as a separate coordinate. -/
noncomputable section
namespace LinearTest.Draw
open Matrix Finset
open scoped MatrixGroups Matrix BigOperators Classical

abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R
abbrev Good (R : Type) [CommRing R] := {A : Mat R // IsUnit A.det}

section
variable {R : Type} [CommRing R]

def scale (d : Rˣ) : Mat R :=
  diagonal (fun i => if i = 0 then d.val else 1)

theorem scale_apply (d : Rˣ) (A : Mat R) (i j : Fin 3) :
    (scale d * A) i j = if i = 0 then d.val * A i j else A i j := by
  simp [scale, diagonal_mul, ite_mul]

theorem det_scale (d : Rˣ) : (scale d).det = d.val := by
  simp [scale, det_diagonal, Fin.prod_univ_three]

theorem scale_cancel (d : Rˣ) : scale d⁻¹ * scale d = 1 := by
  rw [scale,scale,diagonal_mul_diagonal,← diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : i = 0 <;> simp [h]

def normalize (A : Good R) : SL(3,R) :=
  ⟨scale A.2.unit⁻¹ * A.val, by
    rw [det_mul,det_scale]
    exact A.2.unit.inv_val⟩

def expand (u : Rˣ) (B : SL(3,R)) : Good R :=
  ⟨scale u * B.val, by
    rw [det_mul,det_scale,B.property,mul_one]
    exact u.isUnit⟩

theorem det_expand (u : Rˣ) (B : SL(3,R)) : (expand u B).property.unit = u := by
  apply Units.ext
  change (scale u * B.val).det = u.val
  rw [det_mul,det_scale,B.property,mul_one]

theorem expand_normalize (A : Good R) : expand A.2.unit (normalize A) = A := by
  apply Subtype.ext
  change scale A.2.unit * (scale A.2.unit⁻¹ * A.val) = A.val
  rw [← mul_assoc,show scale A.2.unit * scale A.2.unit⁻¹ = 1 by
    simpa only [inv_inv] using scale_cancel A.2.unit⁻¹,one_mul]

theorem normalize_expand (u : Rˣ) (B : SL(3,R)) : normalize (expand u B) = B := by
  apply Subtype.ext
  change scale (expand u B).2.unit⁻¹ * (scale u * B.val) = B.val
  rw [det_expand,← mul_assoc,scale_cancel,one_mul]

def split (R : Type) [CommRing R] : Good R ≃ Rˣ × SL(3,R) where
  toFun A := (A.2.unit, normalize A)
  invFun x := expand x.1 x.2
  left_inv := expand_normalize
  right_inv _ := Prod.ext (det_expand _ _) (normalize_expand _ _)

/-- Sampling failure is explicit. It can be sent to the positive pin. -/
def sample (A : Mat R) : Option (SL(3,R)) :=
  if h : IsUnit A.det then some (normalize ⟨A,h⟩) else none

theorem sample_good (A : Good R) : sample A.val = some (normalize A) := by
  simp [sample,A.property]

def fiber (B : SL(3,R)) : {A : Mat R // sample A = some B} ≃ Rˣ where
  toFun A := (show IsUnit A.val.det from by
    by_contra h
    have he := A.property
    rw [sample,dif_neg h] at he
    contradiction).unit
  invFun u := ⟨(expand u B).val, by rw [sample_good,normalize_expand]⟩
  left_inv A := by
    have hu : IsUnit A.val.det := by
      by_contra h
      have he := A.property
      rw [sample,dif_neg h] at he
      contradiction
    have he : normalize ⟨A.val,hu⟩ = B :=
      Option.some.inj ((sample_good ⟨A.val,hu⟩).symm.trans A.property)
    apply Subtype.ext
    change (expand hu.unit B).val = A.val
    refine (congrArg (fun b => (expand hu.unit b).val) he.symm).trans ?_
    exact congrArg Subtype.val (expand_normalize ⟨A.val,hu⟩)
  right_inv u := det_expand u B

theorem fiber_size (B : SL(3,R)) :
    Nat.card {A : Mat R // sample A = some B} = Nat.card Rˣ :=
  Nat.card_congr (fiber B)

def toGL (R : Type) [CommRing R] : Good R ≃ GL (Fin 3) R where
  toFun A := ((isUnit_iff_isUnit_det A.val).mpr A.property).unit
  invFun A := ⟨A.val,isUnits_det_units A⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext rfl

end

theorem field_count (F : Type) [Field F] [Fintype F] (hc : Fintype.card F = 2) :
    Nat.card (Good F) = 168 := by
  rw [Nat.card_congr (toGL F), card_GL_field, hc,Fin.prod_univ_three]
  decide

theorem binary_count : Fintype.card (Good (ZMod 2)) = 168 := by
  rw [← Nat.card_eq_fintype_card]
  exact field_count (ZMod 2) (ZMod.card 2)

theorem binary_total : Fintype.card (Mat (ZMod 2)) = 512 := by
  change Fintype.card (Fin 3 → Fin 3 → ZMod 2) = 512
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rfl

end LinearTest.Draw
