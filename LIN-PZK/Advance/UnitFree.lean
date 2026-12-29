import Advance.UnitQueries
import Advance.LineSums
import Advance.AcrossFamily

/-! The concrete block-diagonal sum of the group shifts on the disjoint
free cores. Its rows and its columns satisfy the exact block equations.
No relation between the group sizes and the number of components is used. -/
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


def shifts (i : I) (a : L i) (x : B i) := e i ((P i).act a x)

omit [Fintype Z] [Fintype I] [∀ i, Fintype (B i)] [∀ i, Fintype (L i)] in
theorem shifts_inj (i : I) (x : B i) :
    Function.Injective (fun a => shifts e P i a x) :=
  (e i).injective.comp ((P i).inj x)

omit [Fintype Z] [Fintype I] [∀ i, Fintype (B i)] in
include he in
theorem separate_inj : Function.Injective (fun p : Σ i, B i => e p.1 p.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hh
  by_cases hij : i=j
  · subst j
    exact congrArg (Sigma.mk i) ((e i).injective hh)
  · exact (Set.disjoint_left.mp (he i j hij) ⟨x,hh⟩ ⟨y,rfl⟩).elim

def packet (c : ∀ i, L i → ℂ) :=
  ∑ i, pointColumns (e i) * shiftCombination (P i).act (c i) * (pointColumns (e i))ᴴ

include he in
theorem packet_rows (c : ∀ i, L i → ℂ) (i : I) :
    (pointColumns (e i))ᴴ * packet e P c =
      shiftCombination (P i).act (c i) * (pointColumns (e i))ᴴ := by
  rw [packet,Matrix.mul_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pointColumns_isometry (e i).injective,Matrix.one_mul]
  · intro j _ hij
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pointColumns_orthogonal (he i j (Ne.symm hij)),
      Matrix.zero_mul,Matrix.zero_mul]

include he in
theorem packet_entry (c : ∀ i, L i → ℂ) (i : I) :
    packet e P c * pointColumns (e i) =
      pointColumns (e i) * shiftCombination (P i).act (c i) := by
  rw [packet,Matrix.sum_mul,sum_eq_single_of_mem i (mem_univ _)]
  · rw [Matrix.mul_assoc,pointColumns_isometry (e i).injective,Matrix.mul_one]
  · intro j _ hij
    rw [Matrix.mul_assoc,pointColumns_orthogonal (he j i hij),Matrix.mul_zero]

include he in
theorem packet_columns (c : ∀ i, L i → ℂ) :
    columnShifts (fun i => e i) (shifts e P) (packet e P c) := by
  intro i
  refine ⟨c i,?_⟩
  have h : (packet e P c).submatrix id (e i) = packet e P c * pointColumns (e i) := by
    ext z x
    simp [Matrix.mul_apply,pointColumns,mul_ite]
  rw [h,packet_entry e he P]
  simp only [shiftCombination,Matrix.mul_sum,Matrix.mul_smul,pointColumns_mul]
  rfl

end LinearTest.Path.Halo
