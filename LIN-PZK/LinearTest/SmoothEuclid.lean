import LinearTest.SmoothPivot
/-! # Elimination with a changing set of unreduced columns. -/
noncomputable section
namespace LinearTest.Levi.Integral
open Matrix Finset
open scoped Matrix Classical
variable {d : ℕ}

theorem sweep (P : Mat d → Prop)
    (step : ∀ i j, i ≠ j → ∀ c M, P (transvection i j c * M) → P M)
    {s : Finset (Fin d)} {i : Fin d} (hi : i ∈ s)
    {A : Mat d} (h : Valid s A) (hp : A i i = 1) :
    ∃ B : Mat d, Valid s B ∧ (P B → P A) ∧ ∀ j, B j i = if j = i then 1 else 0 := by
  have aux (t : Finset (Fin d)) :
      ∃ B : Mat d, Valid s B ∧ (P B → P A) ∧ B i i = 1 ∧
      ∀ j ∈ t, B j i = if j = i then 1 else 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨A,h,id,hp,by simp⟩
    | @insert j t hj ih =>
      obtain ⟨B,hB,he,hp',hz⟩ := ih
      by_cases hji : j = i
      · refine ⟨B,hB,he,hp',?_⟩
        intro k hk
        rcases mem_insert.mp hk with rfl | ht
        · simp [hji,hp']
        exact hz _ ht
      let C := transvection j i (-B j i) * B
      refine ⟨C,valid_step hB hji hi _,fun hC => he (step j i hji _ _ hC),?_,?_⟩
      · exact (transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hji) _ _).trans hp'
      intro k hk
      rcases mem_insert.mp hk with rfl | ht
      · simp [C,hp',hji]
      have hne : k ≠ j := by rintro rfl; contradiction
      exact (transvection_mul_apply_of_ne _ _ _ _ hne _ _).trans (hz _ ht)
  obtain ⟨B,hB,hp',_,hz⟩ := aux univ
  exact ⟨B,hB,hp',fun j => hz _ (mem_univ j)⟩

theorem eliminate (P : Mat d → Prop) (base : P 1)
    (step : ∀ i j, i ≠ j → ∀ c M, P (transvection i j c * M) → P M)
    (A : Mat d) (hd : A.det = 1) : P A := by
  have aux (s : Finset (Fin d)) : ∀ M : Mat d, Valid s M → P M := by
    induction s using Finset.induction_on with
    | empty =>
      intro M hm
      have he : M = 1 := by ext i j; rw [hm.2 j (by simp),one_apply]
      rwa [he]
    | @insert i s hi ih =>
      intro M hm
      have hpos : i ∈ insert i s := mem_insert_self _ _
      have next (B : Mat d) (hB : Valid (insert i s) B) (hp : B i i = 1) : P B := by
        obtain ⟨C,hC,hP,hz⟩ := sweep P step hpos hB hp
        apply hP
        apply ih
        refine ⟨hC.1,?_⟩
        intro j hj k
        by_cases hji : j = i
        · subst j
          exact hz k
        exact hC.2 _ (by simp [hj,hji]) _
      rcases s.eq_empty_or_nonempty with hs | ⟨j,hj⟩
      · exact next M hm (last_pivot (by simpa [hs] using hm))
      have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      apply pivot_integer P step i (↑(insert i s : Finset (Fin d))) hpos
        (Valid (insert i s)) _ _ _ M hm
      · exact fun _ _ _ hl hkl c _ h => valid_step h hkl hl c
      · exact fun _ h hd => unimodular h hpos hd
      · intro B hB hu
        obtain ⟨C,hdC,he,hp,_,hrest,hzero⟩ := clean_pair P step B i j hij hu
        apply he
        apply next C _ hp
        refine ⟨hdC.trans hB.1,?_⟩
        intro l hl k
        have hil : i ≠ l := fun e => hl (e ▸ hpos)
        have hjl : j ≠ l := fun e => hl (e ▸ mem_insert_of_mem hj)
        have hz := hzero l ((hB.2 l hl i).trans (if_neg hil)) ((hB.2 l hl j).trans (if_neg hjl))
        by_cases hki : k = i
        · subst k
          exact hz.1.trans (if_neg hil).symm
        by_cases hkj : k = j
        · subst k
          exact hz.2.trans (if_neg hjl).symm
        exact (hrest k l hki hkj).trans (hB.2 l hl k)
  exact aux univ A ⟨hd,by simp⟩

end LinearTest.Levi.Integral
