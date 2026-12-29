import LinearTest.RepairSystem

/-! # Rounding three separately specified corner words to one triangle word. -/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star
open scoped BigOperators Classical
variable {F V E T K : Type} [Fintype F] (G : Flags F V E T)

def conflict (z : V → T → K) (t : T) :=
  ∃ i, G.tri i = t ∧ z (G.base i) t ≠ z (G.head i) t

omit [Fintype F] in
theorem round_point (hf : G.Full) (z : V → T → K) :
    ∃ f, ∀ i, G.mismatch z f i ≤ ind (G.conflict z (G.tri i)) := by
  obtain ⟨r,hr⟩ := Function.surjective_iff_hasRightInverse.mp hf.1
  refine ⟨fun t => z (G.base (r t)) t,?_⟩
  intro i
  apply ind_mono
  change z (G.base i) (G.tri i) ≠ z (G.base (r (G.tri i))) (G.tri i) → _
  intro h
  rcases hf.2 i (r (G.tri i)) (hr _).symm with he|he|he
  · rw [he] at h
    exact (h rfl).elim
  · rw [he] at h
    exact ⟨i,rfl,h⟩
  · rw [he] at h
    exact ⟨G.flip i,G.tri_flip i,by rwa [G.base_flip]⟩

theorem round_word [Fintype T] (hf : G.Full) (hs : G.Six) (z : V → T → K) :
    ∃ f, (𝔼 i, G.mismatch z f i) ≤ 6 * 𝔼 i, G.disagree z i := by
  obtain ⟨f,hf'⟩ := G.round_point hf z
  have hh (t : T) : ind (G.conflict z t) ≤
      ∑ i ∈ univ.filter (fun i => G.tri i = t), G.disagree z i := by
    unfold ind
    split
    · rename_i h
      obtain ⟨i,rfl,hn⟩ := h
      have he : G.disagree z i = 1 := if_pos hn
      rw [← he]
      exact single_le_sum (f:=G.disagree z) (fun _ _ => (ind_mem _).1) (by simp)
    · exact sum_nonneg fun _ _ => (ind_mem _).1
  have he := sum_le_sum (s:=univ) fun t _ => hh t
  rw [sum_fiberwise univ G.tri (G.disagree z)] at he
  refine ⟨f,(expect_le_expect (s:=univ) fun i _ => hf' i).trans ?_⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    G.triangle_sum hs (fun t => ind (G.conflict z t)),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)

omit [Fintype F] in
theorem mismatch_triangle (z : V → T → K) (f g : T → K) (i : F) :
    G.mismatch z g i ≤ G.mismatch z f i + ind (g (G.tri i) ≠ f (G.tri i)) := by
  apply le_trans _ (ind_or _ _)
  apply ind_mono
  exact fun h => or_iff_not_imp_left.mpr (fun hn he => h ((not_not.mp hn).trans he.symm))

variable [Field K] {L : V → Submodule K (T → K)} {P : E → Submodule K (T → K)}

theorem bad_le_disagree [Fintype E] (hp : G.PanelDistance P) (hc : G.Compatible L P)
    {z : V → T → K} (hz : Valid L z) :
    (𝔼 i, G.bad z i) ≤ 2 * 𝔼 i, G.disagree z i := by
  have h := sum_le_sum (s := univ) fun e _ => G.cell_distance hp hc hz e
  unfold cell at h
  rw [sum_fiberwise univ G.edge (G.bad z),← mul_sum,sum_fiberwise univ G.edge (G.disagree z)] at h
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

def erasedView (z : V → T → K) (ok : V → Prop) (v : V) := if ok v then z v else 0

omit [Fintype F] in
theorem erased_mismatch (z : V → T → K) (ok : V → Prop) (f : T → K) (i : F) :
    G.mismatch (erasedView z ok) f i ≤ G.mismatch z f i + ind (¬ok (G.base i)) := by
  apply le_trans _ (ind_or _ _)
  apply ind_mono
  intro h
  by_cases ho : ok (G.base i)
  · left
    simpa [erasedView,ho] using h
  · exact Or.inr ho

omit [Fintype F] in
theorem erased_disagree (z : V → T → K) (ok : V → Prop) (i : F) :
    G.disagree (erasedView z ok) i ≤
      G.disagree z i + (ind (¬ok (G.base i)) + ind (¬ok (G.base (G.swap i)))) := by
  apply le_trans _ (add_le_add le_rfl (ind_or _ _))
  apply le_trans _ (ind_or _ _)
  apply ind_mono
  intro h
  by_cases ho : ok (G.base i)
  · by_cases hh : ok (G.head i)
    · left
      simpa [erasedView,ho,hh] using h
    · exact Or.inr (Or.inr hh)
  · exact Or.inr (Or.inl ho)

variable [Fintype V] [Fintype E] [Fintype T] [Nonempty F] {β ξ : ℝ}

theorem separate_words (hf : G.Full) (hs : G.Six) (hu : G.Upper β) (hc : G.Connected)
    (hb : 0 ≤ β) (hb' : β < 1/16)
    (hξ : 0 < ξ) (hξ' : 2*(β/(1-β)) + β < ξ/256)
    (hd : G.PanelDistance P) (hp : G.Compatible L P) (ha : G.LocalAgreement L P ξ)
    {B : ℕ} (hbnd : ∀ v, (G.star v).card ≤ B)
    (z : V → T → K) (ok : V → Prop) (hz : ∀ v, ok v → z v ∈ L v)
    (herr : 2*(𝔼 i, G.disagree z i) + 4*(𝔼 i, ind (¬ok (G.base i))) < ξ/512) :
    ∃ g ∈ G.code L, (𝔼 i, G.mismatch z g i) ≤
      (12+2*(B:ℝ)) * (𝔼 i, G.disagree z i) +
      (1+4*(B:ℝ)) * (𝔼 i, ind (¬ok (G.base i))) := by
  obtain ⟨f,hf'⟩ := G.round_word hf hs z
  have hv : Valid L (erasedView z ok) := by
    intro v
    unfold erasedView
    split
    · exact hz _ (by assumption)
    · exact (L v).zero_mem
  have hm := expect_le_expect (s:=univ) fun i _ => G.erased_mismatch z ok f i
  have hj := expect_le_expect (s:=univ) fun i _ => G.erased_disagree z ok i
  rw [expect_add_distrib] at hm
  rw [expect_add_distrib,expect_add_distrib,G.swap_expect (fun i => ind (¬ok (G.base i)))] at hj
  have hbad := G.bad_le_disagree hd hp hv
  obtain ⟨g,hg,hcost⟩ := G.repair hf hu hc hb hb' hξ hξ' hd hp ha hbnd _ hv
    (by linarith only [herr,hbad,hj]) f
  have ht := expect_le_expect (s:=univ) fun i _ => G.mismatch_triangle z f g i
  rw [expect_add_distrib] at ht
  have hB := Nat.cast_nonneg (α:=ℝ) B
  exact ⟨g,hg,by linarith only [ht,hcost,hf',hm,mul_le_mul_of_nonneg_left hj hB,
    mul_le_mul_of_nonneg_left hbad hB]⟩

end LinearTest.Repair.Flags
