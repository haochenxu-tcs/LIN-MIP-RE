import LinearTest.DrawEliminate

/-! # Elementary generation over the integers
A descent on the absolute diagonal entry replaces the field test.
The invariant `valid` lets us use the same descent in columns zero
and one, preserving the previously reduced column. -/
noncomputable section
namespace LinearTest.Draw
open Matrix
open scoped MatrixGroups Matrix

theorem pivot_integer (P : Mat ℤ → Prop)
    (step : ∀ i j, i ≠ j → ∀ c M, P (transvection i j c * M) → P M)
    (i : Fin 3) (s : Set (Fin 3)) (hi : i ∈ s)
    (valid : Mat ℤ → Prop)
    (stable : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ c M, valid M → valid (transvection j k c * M))
    (crit : ∀ M, valid M → (∀ j ∈ s, M i i ∣ M j i) → IsUnit (M i i))
    (unit : ∀ M, valid M → IsUnit (M i i) → P M)
    (A : Mat ℤ) (ha : valid A) : P A := by
  have witness (M : Mat ℤ) (hm : valid M) (hu : ¬ IsUnit (M i i)) :
      ∃ j ∈ s, j ≠ i ∧ ¬ M i i ∣ M j i := by
    by_contra! h
    apply hu
    apply crit M hm
    intro j hj
    by_cases hji : j = i
    · rw [hji]
    · exact h j hj hji
  have nonzero (n : ℕ) (M : Mat ℤ) (hm : valid M) (hn : (M i i).natAbs = n)
      (hx : M i i ≠ 0) : P M := by
    induction n using Nat.strong_induction_on generalizing M with
    | h n ih =>
      by_cases hu : IsUnit (M i i)
      · exact unit M hm hu
      obtain ⟨j,hj,hji,hnd⟩ := witness M hm hu
      let B := transvection i j 1 * M
      let C := transvection j i (-1) * B
      let D := transvection i j 1 * C
      let E := transvection i j (M j i / M i i) * D
      have he : valid E := stable i hi j hj hji.symm _ _
        (stable i hi j hj hji.symm _ _ (stable j hj i hi hji _ _
          (stable i hi j hj hji.symm _ _ hm)))
      have hrem : E i i = M j i % M i i := by
        simp [E,D,C,B,hji,hji.symm]
        linarith [Int.emod_add_ediv (M j i) (M i i)]
      have hlt : (E i i).natAbs < n := by
        rw [hrem,← hn]
        have hh := Int.emod_lt_abs (M j i) hx
        have hh' := Int.emod_nonneg (M j i) hx
        rw [← Int.natCast_natAbs] at hh
        omega
      have hne : E i i ≠ 0 := by
        rw [hrem]
        exact mt Int.dvd_iff_emod_eq_zero.mpr hnd
      apply step i j hji.symm 1
      apply step j i hji (-1)
      apply step i j hji.symm 1
      apply step i j hji.symm (M j i / M i i)
      exact ih _ hlt E he rfl hne
  by_cases hx : A i i = 0
  · by_cases hu : IsUnit (A i i)
    · exact unit A ha hu
    obtain ⟨j,hj,hji,hnd⟩ := witness A ha hu
    apply step i j hji.symm 1
    apply nonzero _ _ (stable i hi j hj hji.symm 1 A ha) rfl
    simpa [hx] using hnd
  · exact nonzero _ A ha rfl hx

def FirstClean (A : Mat ℤ) : Prop :=
  A.det = 1 ∧ A 0 0 = 1 ∧ A 1 0 = 0 ∧ A 2 0 = 0

theorem first_stable (j : Fin 3) (hj : j ≠ 0) (k : Fin 3) (hk : k ≠ 0) (hjk : j ≠ k)
    (c : ℤ) (M : Mat ℤ) (hm : FirstClean M) : FirstClean (transvection j k c * M) := by
  obtain ⟨hd,h00,h10,h20⟩ := hm
  have hz : M k 0 = 0 := by
    have hc : k = 1 ∨ k = 2 := by omega
    rcases hc with rfl|rfl <;> assumption
  refine ⟨by rw [det_mul,det_transvection_of_ne _ _ hjk,hd,one_mul],
    (transvection_mul_apply_of_ne _ _ _ _ hj.symm _ _).trans h00,?_,?_⟩
  · by_cases h : 1 = j
    · rw [h,transvection_mul_apply_same,hz,← h,h10,mul_zero,add_zero]
    · exact (transvection_mul_apply_of_ne _ _ _ _ h _ _).trans h10
  · by_cases h : 2 = j
    · rw [h,transvection_mul_apply_same,hz,← h,h20,mul_zero,add_zero]
    · exact (transvection_mul_apply_of_ne _ _ _ _ h _ _).trans h20

theorem first_unit (M : Mat ℤ) (hm : M.det = 1)
    (h : ∀ j ∈ (Set.univ : Set (Fin 3)), M 0 0 ∣ M j 0) : IsUnit (M 0 0) := by
  obtain ⟨x,hx⟩ := h 1 (Set.mem_univ _)
  obtain ⟨y,hy⟩ := h 2 (Set.mem_univ _)
  rw [isUnit_iff_dvd_one,← hm,det_fin_three,hx,hy]
  refine ⟨M 1 1 * M 2 2 - M 1 2 * M 2 1 - M 0 1 * x * M 2 2 +
    M 0 1 * M 1 2 * y + M 0 2 * x * M 2 1 - M 0 2 * M 1 1 * y,?_⟩
  ring

theorem second_unit (M : Mat ℤ) (hm : FirstClean M)
    (h : ∀ j ∈ {k : Fin 3 | k ≠ 0}, M 1 1 ∣ M j 1) : IsUnit (M 1 1) := by
  obtain ⟨hd,h00,h10,h20⟩ := hm
  obtain ⟨x,hx⟩ := h 2 (by decide)
  rw [isUnit_iff_dvd_one,← hd,det_fin_three,h00,h10,h20,hx]
  refine ⟨M 2 2 - M 1 2 * x,?_⟩
  ring

theorem elementary_integer (P : Mat ℤ → Prop) (base : P 1)
    (step : ∀ i j, i ≠ j → ∀ c M, P (transvection i j c * M) → P M)
    (A : Mat ℤ) (hd : A.det = 1) : P A := by
  apply pivot_integer P step 0 Set.univ (Set.mem_univ _) (fun M => M.det = 1) _
    first_unit _ A hd
  · intro i _ j _ hij c M hm
    rw [det_mul,det_transvection_of_ne _ _ hij,hm,one_mul]
  · intro B db ub
    obtain ⟨C,dc,pc,c00,c10,_,_⟩ := clean_pair P step B 0 1 (by decide) ub
    let D := transvection (2:Fin 3) 0 (-C 2 0) * C
    have dd : D.det = 1 := by
      unfold D
      rw [det_mul,det_transvection_of_ne _ _ (by decide),dc,db,one_mul]
    have d00 : D 0 0 = 1 := (transvection_mul_apply_of_ne _ _ _ _ (by decide : (0:Fin 3) ≠ 2) _ _).trans c00
    have d10 : D 1 0 = 0 := (transvection_mul_apply_of_ne _ _ _ _ (by decide : (1:Fin 3) ≠ 2) _ _).trans c10
    have d20 : D 2 0 = 0 := by simp [D,c00]
    apply pc
    apply step 2 0 (by decide) (-C 2 0)
    apply pivot_integer P step 1 {k | k ≠ 0} (by decide) FirstClean first_stable
      second_unit _ D ⟨dd,d00,d10,d20⟩
    intro U hu u11
    obtain ⟨du,u00,u10,u20⟩ := hu
    obtain ⟨V,dv,pv,v11,v21,vrest,vzero⟩ := clean_pair P step U 1 2 (by decide) u11
    obtain ⟨v10,v20⟩ := vzero 0 u10 u20
    have v00 := (vrest 0 0 (by decide) (by decide)).trans u00
    exact pv (clean_upper P base step V (dv.trans du) v00 v10 v20 v11 v21)

end LinearTest.Draw
