import LinearTest.DrawLaw

/-! # Elementary row reduction without division by a nonunit
The arguments use only invertible pivots. A homomorphism to a field
detecting units supplies the two required pivots. -/
noncomputable section
namespace LinearTest.Draw
open Matrix
open scoped MatrixGroups Matrix

variable {R : Type} [CommRing R]

/-- Make the entry in position (i,i) one and the entry (j,i) zero.
Every other row stays fixed and common zeroes of rows i and j persist. -/
theorem clean_pair (P : Mat R → Prop)
    (step : ∀ i j, i ≠ j → ∀ c M, P (transvection i j c * M) → P M)
    (A : Mat R) (i j : Fin 3) (hij : i ≠ j) (hu : IsUnit (A i i)) :
    ∃ B : Mat R, B.det = A.det ∧ (P B → P A) ∧ B i i = 1 ∧ B j i = 0 ∧
      (∀ k l, k ≠ i → k ≠ j → B k l = A k l) ∧
      (∀ l, A i l = 0 → A j l = 0 → B i l = 0 ∧ B j l = 0) := by
  let d := hu.unit.inv
  have hi : d * A i i = 1 := hu.unit.inv_val
  let M := transvection j i (-A j i * d) * A
  have hm : M j i = 0 := by
    unfold M
    rw [transvection_mul_apply_same,mul_assoc,hi]
    ring
  let N := transvection j i 1 * M
  have hn : N j i = A i i := by
    dsimp only [N]
    rw [transvection_mul_apply_same,hm,zero_add,one_mul]
    exact transvection_mul_apply_of_ne _ _ _ _ hij _ _
  have hn' : N i i = A i i := by
    simp [N,M,hij]
  let O := transvection i j (d - 1) * N
  have ho : O i i = 1 := by
    dsimp only [O]
    rw [transvection_mul_apply_same,hn,hn',sub_mul,hi,one_mul]
    ring
  let B := transvection j i (-A i i) * O
  refine ⟨B,?_,?_,?_,?_,?_,?_⟩
  · simp only [B,O,N,M,det_mul,det_transvection_of_ne _ _ hij,det_transvection_of_ne _ _ hij.symm,
      one_mul]
  · intro hb
    apply step j i hij.symm (-A j i * d)
    apply step j i hij.symm 1
    apply step i j hij (d - 1)
    exact step j i hij.symm (-A i i) _ hb
  · exact (transvection_mul_apply_of_ne _ _ _ _ hij _ _).trans ho
  · simp [B,ho,show O j i = A i i from
      (transvection_mul_apply_of_ne _ _ _ _ hij.symm _ _).trans hn]
  · intro k l hki hkj
    simp [B,O,N,M,hki,hkj]
  · intro l hil hjl
    simp [B,O,N,M,hij,hij.symm,hil,hjl]

/-- Eliminate the upper triangular unipotent remainder by three row additions. -/
theorem clean_upper (P : Mat R → Prop) (base : P 1)
    (step : ∀ i j, i ≠ j → ∀ c M, P (transvection i j c * M) → P M)
    (A : Mat R) (hd : A.det = 1) (h00 : A 0 0 = 1) (h10 : A 1 0 = 0)
    (h20 : A 2 0 = 0) (h11 : A 1 1 = 1) (h21 : A 2 1 = 0) : P A := by
  have h22 : A 2 2 = 1 := by simpa [det_fin_three,h00,h10,h20,h11,h21] using hd
  let M := transvection (1:Fin 3) 2 (-A 1 2) * A
  let N := transvection (0:Fin 3) 2 (-A 0 2) * M
  let B := transvection (0:Fin 3) 1 (-A 0 1) * N
  have he : B = 1 := by
    ext i j
    have cases3 : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      simp (disch := decide) [B,N,M,Matrix.one_apply,h00,h10,h20,h11,h21,h22,
        transvection_mul_apply_of_ne]
  apply step 1 2 (by decide) (-A 1 2)
  apply step 0 2 (by decide) (-A 0 2)
  apply step 0 1 (by decide) (-A 0 1)
  change P B
  rw [he];exact base

section
variable {F : Type} [Field F] (q : R →+* F)
    (hq : ∀ x, IsUnit x ↔ q x ≠ 0)

include hq

theorem pivot_first (A : Mat R) (hd : A.det = 1) :
    ∃ c d : R, IsUnit (A 0 0 + c * A 1 0 + d * A 2 0) := by
  by_cases h₀ : q (A 0 0) = 0
  · by_cases h₁ : q (A 1 0) = 0
    · refine ⟨0,1,(hq _).mpr ?_⟩
      simp only [map_add,map_mul,map_zero,map_one,h₀,zero_mul,zero_add,one_mul]
      intro h₂
      have ha := congrArg q hd
      simp [det_fin_three,h₀,h₁,h₂] at ha
    · exact ⟨1,0,(hq _).mpr (by simp [h₀,h₁])⟩
  · exact ⟨0,0,(hq _).mpr (by simp [h₀])⟩

theorem pivot_second (A : Mat R) (hd : A.det = 1) (h10 : A 1 0 = 0) (h20 : A 2 0 = 0) :
    ∃ c : R, IsUnit (A 1 1 + c * A 2 1) := by
  by_cases h₁ : q (A 1 1) = 0
  · refine ⟨1,(hq _).mpr ?_⟩
    simp only [map_add,map_mul,map_one,h₁,zero_add,one_mul]
    intro h₂
    have ha := congrArg q hd
    simp [det_fin_three,h10,h20,h₁,h₂] at ha
  · exact ⟨0,(hq _).mpr (by simp [h₁])⟩

theorem elementary_three (P : Mat R → Prop) (base : P 1)
    (step : ∀ i j, i ≠ j → ∀ c M, P (transvection i j c * M) → P M)
    (A : Mat R) (hd : A.det = 1) : P A := by
  obtain ⟨c,d,h⟩ := pivot_first q hq A hd
  let B := transvection (0:Fin 3) 2 d * (transvection 0 1 c * A)
  have db : B.det = 1 := by
    simp only [B,det_mul,det_transvection_of_ne 0 2 (by decide : (0:Fin 3) ≠ 2),
      det_transvection_of_ne 0 1 (by decide : (0:Fin 3) ≠ 1),hd,one_mul]
  have ub : IsUnit (B 0 0) := by
    unfold B
    rw [transvection_mul_apply_same,transvection_mul_apply_same,
      transvection_mul_apply_of_ne _ _ _ _ (by decide)]
    exact h
  obtain ⟨C,dc,pc,c00,c10,_,_⟩ := clean_pair P step B 0 1 (by decide) ub
  let D := transvection (2:Fin 3) 0 (-C 2 0) * C
  have dd : D.det = 1 := by
    rw [show D = transvection 2 0 (-C 2 0) * C from rfl,det_mul,det_transvection_of_ne _ _ (by decide),
      dc,db,one_mul]
  have d00 : D 0 0 = 1 := (transvection_mul_apply_of_ne _ _ _ _ (by decide : (0:Fin 3) ≠ 2) _ _).trans c00
  have d10 : D 1 0 = 0 := (transvection_mul_apply_of_ne _ _ _ _ (by decide : (1:Fin 3) ≠ 2) _ _).trans c10
  have d20 : D 2 0 = 0 := by simp [D,c00]
  obtain ⟨e,hu⟩ := pivot_second q hq D dd d10 d20
  let U := transvection (1:Fin 3) 2 e * D
  have du : U.det = 1 := by
    simp only [U,det_mul,det_transvection_of_ne 1 2 (by decide : (1:Fin 3) ≠ 2),dd,one_mul]
  have u00 : U 0 0 = 1 := (transvection_mul_apply_of_ne _ _ _ _ (by decide : (0:Fin 3) ≠ 1) _ _).trans d00
  have u10 : U 1 0 = 0 := by simp [U,d10,d20]
  have u20 : U 2 0 = 0 := (transvection_mul_apply_of_ne _ _ _ _ (by decide : (2:Fin 3) ≠ 1) _ _).trans d20
  have u11 : IsUnit (U 1 1) := by unfold U; rw [transvection_mul_apply_same];exact hu
  obtain ⟨V,dv,pv,v11,v21,vrest,vzero⟩ := clean_pair P step U 1 2 (by decide) u11
  obtain ⟨v10,v20⟩ := vzero 0 u10 u20
  have v00 := (vrest 0 0 (by decide) (by decide)).trans u00
  have pv' := clean_upper P base step V (dv.trans du) v00 v10 v20 v11 v21
  apply step 0 1 (by decide) c
  apply step 0 2 (by decide) d
  apply pc
  apply step 2 0 (by decide) (-C 2 0)
  apply step 1 2 (by decide) e
  exact pv pv'

end
end LinearTest.Draw
