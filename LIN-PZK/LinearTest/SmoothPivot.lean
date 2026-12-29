import LinearTest.DrawEuclid

/-! # Integral row reduction for arbitrary finite size

Generalizations of Draw.clean_pair and Draw.pivot_integer. The remaining
index set records those columns not yet equal to the identity.
-/
noncomputable section
namespace LinearTest.Levi.Integral
open Matrix Finset
open scoped Matrix Classical
variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

theorem pivot_integer (P : Mat d → Prop)
    (step : ∀ i j, i ≠ j → ∀ c M, P (transvection i j c * M) → P M)
    (i : Fin d) (s : Set (Fin d)) (hi : i ∈ s)
    (valid : Mat d → Prop)
    (stable : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ c M, valid M → valid (transvection j k c * M))
    (crit : ∀ M, valid M → (∀ j ∈ s, M i i ∣ M j i) → IsUnit (M i i))
    (unit : ∀ M, valid M → IsUnit (M i i) → P M)
    (A : Mat d) (ha : valid A) : P A := by
  have witness (M : Mat d) (hm : valid M) (hu : ¬ IsUnit (M i i)) :
      ∃ j ∈ s, j ≠ i ∧ ¬ M i i ∣ M j i := by
    by_contra! h
    apply hu
    apply crit M hm
    intro j hj
    by_cases hji : j = i
    · rw [hji]
    · exact h j hj hji
  have nonzero (n : ℕ) (M : Mat d) (hm : valid M) (hn : (M i i).natAbs = n)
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

theorem clean_pair (P : Mat d → Prop)
    (step : ∀ i j, i ≠ j → ∀ c M, P (transvection i j c * M) → P M)
    (A : Mat d) (i j : Fin d) (hij : i ≠ j) (hu : IsUnit (A i i)) :
    ∃ B : Mat d, B.det = A.det ∧ (P B → P A) ∧ B i i = 1 ∧ B j i = 0 ∧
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

def Valid (s : Finset (Fin d)) (A : Mat d) :=
  A.det = 1 ∧ ∀ j ∉ s, ∀ k, A k j = if k = j then 1 else 0

theorem valid_step {s : Finset (Fin d)} {A : Mat d} (h : Valid s A)
    {i j : Fin d} (hij : i ≠ j) (hj : j ∈ s) (c : ℤ) :
    Valid s (transvection i j c * A) := by
  refine ⟨by rw [det_mul,det_transvection_of_ne _ _ hij,h.1,one_mul],?_⟩
  intro l hl k
  by_cases hk : k = i
  · subst k
    have hne : j ≠ l := by rintro rfl; contradiction
    rw [transvection_mul_apply_same,h.2 l hl j,if_neg hne,mul_zero,add_zero,h.2 l hl]
  exact (transvection_mul_apply_of_ne _ _ _ _ hk _ _).trans (h.2 l hl k)

theorem unimodular {s : Finset (Fin d)} {A : Mat d} (h : Valid s A)
    {i : Fin d} (hi : i ∈ s) (hd : ∀ j ∈ s, A i i ∣ A j i) : IsUnit (A i i) := by
  rw [isUnit_iff_dvd_one,← h.1,det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  by_cases hm : σ i ∈ s
  · exact (hd _ hm).trans (dvd_prod_of_mem _ (mem_univ i))
  · have he : σ i ≠ i := fun e => hm (e.symm ▸ hi)
    have hz : A (σ (σ i)) (σ i) = 0 := by
      rw [h.2 _ hm,if_neg (σ.injective.ne he)]
    rw [show (∏ k, A (σ k) k) = 0 by apply prod_eq_zero (mem_univ (σ i)); exact hz]
    exact dvd_zero _

theorem last_pivot {A : Mat d} {i : Fin d} (h : Valid {i} A) : A i i = 1 := by
  have he : A.det = A i i := by
    rw [det_apply']
    refine (Finset.sum_eq_single 1 ?_ ?_).trans ?_
    · intro σ _ hσ
      obtain ⟨k,hk⟩ := not_forall.mp (mt Equiv.ext hσ)
      change σ k ≠ k at hk
      have hex : ∃ j, j ≠ i ∧ σ j ≠ j := by
        by_cases hm : k = i
        · subst k
          exact ⟨_,hk,σ.injective.ne hk⟩
        exact ⟨k,hm,hk⟩
      obtain ⟨j,hj,hj'⟩ := hex
      have hz : A (σ j) j = 0 := by rw [h.2 j (by simpa using hj),if_neg hj']
      rw [show (∏ k, A (σ k) k) = 0 by apply prod_eq_zero (mem_univ j); exact hz,mul_zero]
    · simp
    · simp only [map_one,Units.val_one,Int.cast_one,one_mul,Equiv.Perm.one_apply]
      apply Finset.prod_eq_single i
      · intro j _ hj
        rw [h.2 j (by simpa using hj),if_pos rfl]
      · simp
  exact he.symm.trans h.1

end LinearTest.Levi.Integral
