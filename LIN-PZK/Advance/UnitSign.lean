import Advance.UnitClass
import Advance.UnitAssemble

/-! The rounded permutation is itself a unitary in the full shift algebra.
Labels of exponent two give exact signs, including on the halo. -/
noncomputable section
namespace LinearTest.Path.Halo
open Matrix Finset Equiv PanelRepair ExpanderMass
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 750000

variable {Z I : Type} [Fintype Z] [Fintype I]
  {B : I → Type} [∀ i, Fintype (B i)]
  {L : I → Type} [∀ i, Group (L i)] [∀ i, Fintype (L i)]
  (e : ∀ i, B i ↪ Z) (he : Separate e) (P : ∀ i, Free (L i) (B i))


theorem assemble_inverse_at (a : ∀ i, L i) (i : I) (x : B i) :
    (assemble e P he a)⁻¹ (e i x) = e i (((P i).perm (a i))⁻¹ x) := by
  apply (assemble e P he a).injective
  rw [Perm.apply_inv_self,assemble_at]
  exact congrArg (e i) (Perm.apply_inv_self ((P i).perm (a i)) x).symm

theorem assemble_rows (a : ∀ i, L i) (i : I) :
    (pointColumns (e i))ᴴ * pointColumns (assemble e P he a) =
      pointColumns ((P i).perm (a i)) * (pointColumns (e i))ᴴ := by
  apply Matrix.conjTranspose_injective
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    pointColumns_adjoint,pointColumns_adjoint,pointColumns_mul,pointColumns_mul]
  exact congrArg pointColumns (funext fun x => assemble_inverse_at e he P a i x)

theorem assemble_member [DecidableEq Z] (a : ∀ i, L i) :
    InShifts e P (pointColumns (assemble e P he a)) := by
  constructor
  · intro i
    let c := fun b => if b = a i then (1:ℂ) else 0
    have hc : shiftCombination (P i).act c = pointColumns ((P i).perm (a i)) := by
      unfold shiftCombination
      rw [sum_eq_single_of_mem (a i) (mem_univ _)]
      · simp only [c,if_true,one_smul]
        rfl
      · intro b _ h
        simp [c,h]
    exact ⟨c,by rw [hc,assemble_rows]⟩
  · refine ⟨1,fun z hz y => ?_⟩
    have hh : z = assemble e P he a y ↔ z = y := by
      have h : assemble e P he a z = assemble e P he a y ↔ z = y :=
        (assemble e P he a).injective.eq_iff
      rwa [assemble_missing e he P a z hz] at h
    simp [pointColumns,hh]

theorem assemble_square (a : ∀ i, L i) (ha : ∀ i, a i * a i = 1) :
    assemble e P he a * assemble e P he a = 1 := by
  ext x
  by_cases h : ∃ i, x ∈ Set.range (e i)
  · obtain ⟨i,y,rfl⟩ := h
    rw [Perm.mul_apply,assemble_at,assemble_at,← (P i).mul,ha,(P i).one]
    rfl
  · have hx : x ∈ missing e := fun i hi => h ⟨i,hi⟩
    rw [Perm.mul_apply,assemble_missing e he P a x hx,assemble_missing e he P a x hx]
    rfl

theorem assemble_sign [DecidableEq Z] (a : ∀ i, L i) (ha : ∀ i, a i * a i = 1) :
    (pointColumns (assemble e P he a)).IsHermitian ∧
    pointColumns (assemble e P he a) ∈ unitaryGroup Z ℂ ∧
    InShifts e P (pointColumns (assemble e P he a)) := by
  have hi : (assemble e P he a)⁻¹ = assemble e P he a :=
    inv_eq_of_mul_eq_one_right (assemble_square e he P a ha)
  exact ⟨by rw [Matrix.IsHermitian,pointColumns_adjoint,hi],
    pointColumns_unitary _,assemble_member _ _ _ _⟩

end LinearTest.Path.Halo
