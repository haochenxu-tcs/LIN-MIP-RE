import LinearTest.ChartsRecovery

/-! # A bounded generating family for every integral chart kernel -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Matrix Finset
open scoped Matrix Classical

variable {r s : ℕ} {A : Type} [AddCommGroup A]

def axis (j : Fin r) : Fin r → ℤ := Pi.single j 1

theorem axis_expand (x : Fin r → ℤ) : ∑ j, x j • axis j = x := by
  funext a
  simp [axis,Finset.sum_apply,Pi.single_apply]

def kernelProj (v : Matrix (Fin r) (Fin s) ℤ) (w : Matrix (Fin s) (Fin r) ℤ) :
    (Fin r → ℤ) →+ (Fin r → ℤ) where
  toFun x := x - (x ᵥ* v) ᵥ* w
  map_zero' := by simp
  map_add' x y := by simp only [add_vecMul]; abel

variable (ρ : (Fin r → ℤ) →+ A)
    (v : Matrix (Fin r) (Fin s) ℤ) (w : Matrix (Fin s) (Fin r) ℤ)

theorem kernelProj_mem (hs : w * v = 1) (x : Fin r → ℤ) :
    (kernelProj v w x) ᵥ* v = 0 := by
  change (x - (x ᵥ* v) ᵥ* w) ᵥ* v = 0
  rw [sub_vecMul,vecMul_vecMul,hs,vecMul_one,sub_self]

def basisLabels : Finset A := univ.image fun j => ρ (kernelProj v w (axis j))

theorem card_basisLabels : (basisLabels ρ v w).card ≤ r := by
  exact card_image_le.trans (by simp)

theorem kernel_labels (z : Fin r → ℤ) (hz : z ᵥ* v = 0) :
    ρ z ∈ AddSubgroup.closure (basisLabels ρ v w : Set A) := by
  have he : (ρ.comp (kernelProj v w)) z = ρ z := by
    change ρ (z - (z ᵥ* v) ᵥ* w) = ρ z
    simp [hz]
  rw [← he, ← axis_expand z,map_sum]
  apply AddSubgroup.sum_mem
  intro j hj
  rw [map_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (mem_image.mpr ⟨j,hj,rfl⟩)) _

end LinearTest.ChartsRecovery
