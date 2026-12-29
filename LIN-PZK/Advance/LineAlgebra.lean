import Advance.LineClass

/-! # The concrete unital subalgebra of row shifts and halo scalars -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 500000
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Group A] [Fintype A]

theorem shift_product (P : Free A X) (c d : A → ℂ) :
    shiftCombination P.act c * shiftCombination P.act d =
      shiftCombination P.act (fun a => ∑ b, c b * d (b⁻¹*a)) := by
  unfold shiftCombination
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,free_mul,Finset.sum_smul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun b => ?_
  simp [Equiv.mulLeft,mul_comm (c a)]

theorem shift_star (P : Free A X) (c : A → ℂ) :
    (shiftCombination P.act c)ᴴ =
      shiftCombination P.act (fun a => star (c a⁻¹)) := by
  simp only [shiftCombination,conjTranspose_sum,conjTranspose_smul]
  refine Fintype.sum_equiv (Equiv.inv A) _ _ fun a => ?_
  change star (c a) • (pointColumns (P.perm a))ᴴ =
    star (c (a⁻¹)⁻¹) • pointColumns (P.act a⁻¹)
  rw [pointColumns_adjoint,inv_inv]
  rfl

theorem shift_comm {G : Type} [CommGroup G] [Fintype G]
    (P : Free G X) (c d : G → ℂ) :
    shiftCombination P.act c * shiftCombination P.act d =
      shiftCombination P.act d * shiftCombination P.act c := by
  unfold shiftCombination
  rw [Matrix.sum_mul,Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,free_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (c j),mul_comm j i]

variable {I : Type} [Fintype I] {B L : I → Type} [∀ i, Fintype (B i)]
    [∀ i, Group (L i)] [∀ i, Fintype (L i)] [DecidableEq Z]
    {e : ∀ i, B i ↪ Z} {P : ∀ i, Free (L i) (B i)} {M N : Matrix Z Z ℂ}

theorem InShifts.add (h : InShifts e P M) (g : InShifts e P N) : InShifts e P (M+N) := by
  obtain ⟨hh,s,hs⟩ := h
  obtain ⟨gg,t,ht⟩ := g
  constructor
  · intro i
    obtain ⟨c,hc⟩ := hh i
    obtain ⟨d,hd⟩ := gg i
    refine ⟨c+d,?_⟩
    rw [Matrix.mul_add,hc,hd,← Matrix.add_mul]
    simp [shiftCombination,add_smul,sum_add_distrib]
  · refine ⟨s+t,fun x hx y => ?_⟩
    rw [Matrix.add_apply,hs _ hx,ht _ hx]
    split <;> simp

theorem InShifts.mul (h : InShifts e P M) (g : InShifts e P N) : InShifts e P (M*N) := by
  obtain ⟨hh,s,hs⟩ := h
  obtain ⟨gg,t,ht⟩ := g
  constructor
  · intro i
    obtain ⟨c,hc⟩ := hh i
    obtain ⟨d,hd⟩ := gg i
    refine ⟨fun a => ∑ b, c b * d (b⁻¹*a),?_⟩
    rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc,hd,← Matrix.mul_assoc,shift_product]
  · refine ⟨s*t,fun x hx y => ?_⟩
    simp [Matrix.mul_apply,hs _ hx,ite_mul,ht _ hx,mul_ite]

theorem inShifts_scalar (e : ∀ i, B i ↪ Z) (P : ∀ i, Free (L i) (B i)) (s : ℂ) :
    InShifts e P (s • (1:Matrix Z Z ℂ)) := by
  constructor
  · intro i
    refine ⟨fun a => if a = 1 then s else 0,?_⟩
    simp [shiftCombination,ite_smul,free_one,Matrix.smul_mul,Matrix.mul_smul]
  · refine ⟨s,fun x _ y => ?_⟩
    simp [Matrix.one_apply,mul_ite]

def shiftAlgebra (e : ∀ i, B i ↪ Z) (P : ∀ i, Free (L i) (B i)) :
    Subalgebra ℂ (Matrix Z Z ℂ) where
  carrier := {M | InShifts e P M}
  add_mem' := fun h g => InShifts.add h g
  mul_mem' := fun h g => InShifts.mul h g
  zero_mem' := by simpa using inShifts_scalar e P 0
  one_mem' := by simpa using inShifts_scalar e P 1
  algebraMap_mem' s := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact inShifts_scalar e P s

end LinearTest.Path
