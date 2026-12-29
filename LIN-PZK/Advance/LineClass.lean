import Advance.LineExternal

/-! # Full shift algebra, including the scalar summand on the complement -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

variable {I Z : Type} [Fintype I] [Fintype Z]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z} {f : ∀ i, Y i ↪ Z}

variable {A : I → Type} [∀ i, Group (A i)] [∀ i, Fintype (A i)]
    {K : Type} [Fintype K] [DecidableEq Z] [∀ i, DecidableEq (X i)]

def InShifts (e : ∀ i, X i ↪ Z) (P : ∀ i, Free (A i) (X i)) (M : Matrix Z Z ℂ) : Prop :=
  (∀ i, ∃ c : A i → ℂ, (pointColumns (e i))ᴴ * M =
    shiftCombination (P i).act c * (pointColumns (e i))ᴴ) ∧
  ∃ s : ℂ, ∀ x ∈ Halo.missing e, ∀ y, M x y = if x = y then s else 0

omit [∀ i, DecidableEq (X i)] [DecidableEq Z] in
theorem ambient_zero (e : ∀ i, X i ↪ Z) (D : ∀ i, Matrix (X i) (X i) ℂ)
    (x : Z) (h : x ∈ Halo.missing e) (y : Z) : ambientBlocks e e D x y = 0 := by
  rw [ambientBlocks,Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  have hh (z : X i) : x ≠ e i z := fun he => h i ⟨z,he.symm⟩
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp [pointColumns,hh]

omit [∀ i, DecidableEq (X i)] [DecidableEq Z] [Fintype Z] [Fintype I] [Fintype K] [∀ i, Fintype (X i)] in
theorem reindex_separate (he : Halo.Separate e) {k : K → I} (hk : Function.Injective k) :
    Halo.Separate (fun j => e (k j)) :=
  fun i j hij => he _ _ (mt (@hk i j) hij)

omit [∀ i, DecidableEq (X i)] [DecidableEq Z] in
theorem row_outside (he : Halo.Separate e) (k : K → I)
    (D : ∀ j, Matrix (X (k j)) (X (k j)) ℂ) (i : I) (hi : ¬∃ j, k j = i) :
    (pointColumns (e i))ᴴ * ambientBlocks (fun j => e (k j)) (fun j => e (k j)) D = 0 := by
  rw [ambientBlocks,Matrix.mul_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
    pointColumns_orthogonal (he i (k j) (fun h => hi ⟨j,h.symm⟩)), Matrix.zero_mul,Matrix.zero_mul]

omit [∀ i, DecidableEq (X i)] [DecidableEq Z] in
theorem row_inside (he : Halo.Separate e) (D : ∀ i, Matrix (X i) (X i) ℂ) (i : I) :
    (pointColumns (e i))ᴴ * ambientBlocks e e D = D i * (pointColumns (e i))ᴴ := by
  rw [ambientBlocks,Matrix.mul_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pointColumns_isometry (e i).injective,Matrix.one_mul]
  · intro j _ hij
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pointColumns_orthogonal (he i j (Ne.symm hij)),
      Matrix.zero_mul,Matrix.zero_mul]

omit [∀ i, DecidableEq (X i)] in
theorem ambient_member (he : Halo.Separate e) {k : K → I} (hk : Function.Injective k)
    (P : ∀ i, Free (A i) (X i)) (c : ∀ j, A (k j) → ℂ) :
    InShifts e P (ambientBlocks (fun j => e (k j)) (fun j => e (k j))
      (fun j => shiftCombination (P (k j)).act (c j))) := by
  constructor
  · intro i
    by_cases hi : ∃ j, k j = i
    · obtain ⟨j,rfl⟩ := hi
      exact ⟨c j,row_inside (reindex_separate he hk) _ j⟩
    · refine ⟨0,?_⟩
      rw [row_outside he k _ i hi]
      simp [shiftCombination]
  · refine ⟨0,fun x hx y => ?_⟩
    rw [ambient_zero _ _ x (fun j => hx (k j)),ite_self]

theorem complete_member (he : Halo.Separate e) {k : K → I} (hk : Function.Injective k)
    (P : ∀ i, Free (A i) (X i)) (c : ∀ j, A (k j) → ℂ) :
    InShifts e P (completeAmbient (fun j => e (k j))
      (fun j => shiftCombination (P (k j)).act (c j))) := by
  constructor
  · intro i
    by_cases hi : ∃ j, k j = i
    · obtain ⟨j,rfl⟩ := hi
      refine ⟨c j,?_⟩
      rw [completeAmbient,Matrix.mul_add,Matrix.mul_one,row_inside (reindex_separate he hk) _ j,
        Matrix.sub_mul,Matrix.one_mul]
      abel
    · refine ⟨fun a => if a = 1 then 1 else 0,?_⟩
      rw [completeAmbient,Matrix.mul_add,Matrix.mul_one,row_outside he k _ i hi]
      simp [shiftCombination,ite_smul,free_one]
  · refine ⟨1,fun x hx y => ?_⟩
    rw [completeAmbient,Matrix.add_apply,ambient_zero _ _ x (fun j => hx (k j)),
      add_zero,Matrix.one_apply]

end LinearTest.Path
