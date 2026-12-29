import Recovery.AlgebraJoint
import Recovery.AlgebraCoverage

/-! # Rank-preserving projection repair in a partition -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] {P : Matrix n n ℂ}

theorem nested_card (S : Finset n) (k : ℕ) (hk : k ≤ Fintype.card n) :
    ∃ T : Finset n, T.card = k ∧ (S ⊆ T ∨ T ⊆ S) := by
  rcases le_total S.card k with h|h
  · obtain ⟨T,hT,_,he⟩ := exists_subsuperset_card_eq (subset_univ S) h
      (by simpa using hk : k ≤ (univ : Finset n).card)
    exact ⟨T,he,Or.inl hT⟩
  · obtain ⟨T,hT,he⟩ := exists_subset_card_eq h
    exact ⟨T,he,Or.inr hT⟩

theorem cut_sub (U : unitaryGroup n ℂ) {S T : Finset n} (h : S ⊆ T) :
    cutProj U S * cutProj U T = cutProj U S := by
  rw [cutProj,cutProj,spectral_mul]
  apply congrArg (spectral U)
  funext i
  by_cases hi : i ∈ S
  · simp [hi,h hi]
  · simp [hi]

theorem cut_projection (U : unitaryGroup n ℂ) (S : Finset n) : Projection (cutProj U S) :=
  ⟨(cut_herm U S).eq,cut_sq U S⟩

theorem edit_cost {Q R : Matrix n n ℂ} (hp : Projection P) (hq : Projection Q)
    (hr : Projection R) (hm : R.trace.re = P.trace.re) (hn : Q*R=Q ∨ R*Q=R) :
    ‖P-R‖^2 ≤ 2 * ‖P-Q‖^2 := by
  have hgap := hp.trace_gap hq
  rw [hp.distance hq] at hgap
  rw [hp.distance hr,hp.distance hq]
  rcases hn with h|h
  · have ht := tr_prod_pos hp.pos (hq.sub hr h).pos
    rw [Matrix.mul_sub,trace_sub,Complex.sub_re] at ht
    linarith only [hm,ht,(abs_le.mp hgap).2]
  · have ht := hp.overlap_le (hr.sub hq h)
    rw [Matrix.mul_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re] at ht
    linarith only [hm,ht,(abs_le.mp hgap).1]

theorem nearest_cut (U : unitaryGroup n ℂ) (hp : Projection P) :
    let t := fun i => (atom U i * P).trace.re
    ∃ S : Finset n, ‖P-cutProj U S‖^2 ≤ 2 * ‖P-diagOp U t‖^2 := by
  intro t
  let S := univ.filter (fun i => 1/2 ≤ t i)
  have hb (i : n) : 0 ≤ t i ∧ t i ≤ 1 := by
    have ha : Projection (atom U i) := cut_projection U {i}
    have hu := hp.overlap_le ha
    rw [trace_mul_comm,atom_trace,Complex.one_re] at hu
    exact ⟨by unfold t;rw [ha.overlap hp];exact sq_nonneg _,hu⟩
  have hd : (diagOp U t).IsHermitian := (diag_pos U (fun i => (hb i).1)).isHermitian
  refine ⟨S,?_⟩
  rw [norm_sub_rev P,norm_sub_rev P,spectral_distance U (ind S) (cut_herm U S) (diag_cut U S) hp,
    spectral_distance U t hd rfl hp,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  change err (ind S i) (t i) ≤ 2 * err (t i) (t i)
  have h : err (t i) (t i) = t i * (1-t i) := by unfold err;ring
  rw [h]
  simp only [ind,S,mem_filter,mem_univ,true_and]
  split
  next hi =>
    unfold err
    linarith only [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr (hb i).2)]
  next hi =>
    unfold err
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hi) (hb i).1]

theorem block_repair (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    (hp : Projection P) :
    ∃ Q : Matrix n n ℂ, Projection Q ∧ Q.rank = P.rank ∧
      (∀ i, Commute Q (E i)) ∧ ‖P-Q‖^2 ≤ 4 * ‖P-compress E P‖^2 := by
  obtain ⟨U,heq,hc⟩ := compress_basis E he ho hu hp
  obtain ⟨S,hs⟩ := nearest_cut U hp
  rw [← heq] at hs
  obtain ⟨T,ht,hT⟩ := nested_card S P.rank (rank_le_card_width P)
  have hr : (cutProj U T).rank = P.rank := by rw [cut_rank,ht]
  have hq := cut_projection U T
  refine ⟨cutProj U T,hq,hr,hc T,?_⟩
  have hm : (cutProj U T).trace.re = P.trace.re := by rw [hq.trace_rank,hp.trace_rank,hr]
  have hn := hT.imp (cut_sub U) (cut_sub U)
  linarith only [hs,edit_cost hp (cut_projection U S) hq hm hn]

theorem tilted_repair [DecidableEq I] {m : Type} [Fintype m]
    (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    (Y : Matrix n m ℂ) (b : ℕ) :
    ∃ (a : I → Fin (b+1)) (P Q : Matrix n n ℂ), Projection P ∧
      P * (tilt E a * Y) = tilt E a * Y ∧ (∃ Z : Matrix m n ℂ, tilt E a * Y * Z = P) ∧
      Projection Q ∧ Q.rank = P.rank ∧ (∀ i, Commute Q (E i)) ∧
      3 * ((b:ℝ)+1) * ‖P-Q‖^2 ≤ 28 * Fintype.card n := by
  obtain ⟨a,P,hp,hy,hz,h⟩ := choose_off_block E he ho hu Y b
  obtain ⟨Q,hq,hr,hc,hb⟩ := block_repair E he ho hu hp
  exact ⟨a,P,Q,hp,hy,hz,hq,hr,hc,
    by linarith only [h,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 3 * ((b:ℝ)+1))]⟩

end LinearTest.Internal.Improvement
