import Advance.LineRect
import Advance.AcrossBasic

/-! # Relative Hilbert–Schmidt error of one partial permutation block -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 500000
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Group A] [Fintype A]

open ExpanderMass

def matchedBlock (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z) : Matrix Y X ℂ :=
  Matrix.of fun y x => if f y = U (e x) then 1 else 0

omit [Fintype X] [Fintype Z] in
theorem matched_mass (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z) (x : X) :
    ∑ y, ‖matchedBlock e f U y x‖^2 ≤ 1 := by
  by_cases h : ∃ y, f y = U (e x)
  · obtain ⟨y,hy⟩ := h
    rw [sum_eq_single_of_mem y (mem_univ _)]
    · simp [matchedBlock,hy]
    · intro z _ hz
      have he : f z ≠ U (e x) := fun he => hz (f.injective (he.trans hy.symm))
      simp [matchedBlock,he]
  · push_neg at h
    simp [matchedBlock,h]

omit [Fintype Z] in
theorem matched_entry (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z) (p : Perm X) (q : Perm Y)
    (y : Y) (x : X) :
    (matchedBlock e f U * pointColumns p - pointColumns q * matchedBlock e f U) y x =
      matchedBlock e f U y (p x) - matchedBlock e f U (q⁻¹ y) x := by
  have h : pointColumns q = (pointColumns ⇑(q⁻¹))ᴴ := by rw [pointColumns_adjoint,inv_inv]
  rw [Matrix.sub_apply,h,pointColumns_row]
  simp [Matrix.mul_apply,pointColumns,mul_ite]

omit [Fintype Z] in
theorem matched_error (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z) (p : Perm X) (q : Perm Y) :
    ‖matchedBlock e f U * pointColumns p - pointColumns q * matchedBlock e f U‖^2 ≤
      2 * ((points {x | ¬∃ y, U (e x) = f y ∧ U (e (p x)) = f (q y)}).card : ℝ) := by
  let D := fun x => ∃ y, U (e x) = f y ∧ U (e (p x)) = f (q y)
  have hn : ((points {x | ¬D x}).card : ℝ) = ∑ x, if D x then 0 else (1:ℝ) := by
    have he (x) : (if D x then 0 else (1:ℝ)) = (if ¬D x then 1 else 0) := by
      by_cases h : D x <;> simp [h]
    have hpoints : points {x | ¬D x} = univ.filter (fun x => ¬D x) := by
      ext; simp
    rw [hpoints]
    conv_rhs => arg 2; ext x; rw [he]
    rw [← sum_filter]
    simp
  rw [HS.sq_entries,sum_comm,hn,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [matched_entry]
  by_cases hx : D x
  · rw [if_pos hx,mul_zero]
    obtain ⟨z,hz,hz'⟩ := hx
    have he (y : Y) : matchedBlock e f U y (p x) = matchedBlock e f U (q⁻¹ y) x := by
      have hq : q⁻¹ y = z ↔ y = q z := by rw [← q.injective.eq_iff,Perm.apply_inv_self]
      simp [matchedBlock,hz,hz',f.injective.eq_iff,hq]
    simp [he]
  · rw [if_neg hx,mul_one]
    have h (y : Y) :
        ‖matchedBlock e f U y (p x) - matchedBlock e f U (q⁻¹ y) x‖^2 ≤
        ‖matchedBlock e f U y (p x)‖^2 + ‖matchedBlock e f U (q⁻¹ y) x‖^2 := by
      simp only [matchedBlock,Matrix.of_apply]; split_ifs <;> norm_num
    refine (sum_le_sum (s:=univ) (fun y _ => h y)).trans ?_
    rw [sum_add_distrib,Equiv.sum_comp (q⁻¹) (fun y => ‖matchedBlock e f U y x‖^2)]
    linarith only [matched_mass e f U (p x),matched_mass e f U x]

end LinearTest.Path
