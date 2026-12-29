import Advance.BlockMatch

/-! # A trace bound for the discarded endpoints in ALT Theorem 5.2 -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}

variable {Q X Y : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : ℝ}
  {E : I → Matrix n n ℂ}

omit [Fintype I] in
theorem remove_edges [DecidableEq I] (hp : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hf : ∀ i Z, F (E i*Z)=E i*F Z)
    (ρ : ℝ) (s : Finset I) :
    ∃ (t : Finset I) (X : Matrix n n ℂ), t ⊆ s ∧
      (∀ i ∈ t, ∀ j ∈ t, ¬testEdge F ρ (E i) (E j)) ∧
      (1-Xᴴ*X).PosSemidef ∧
      (∀ i ∉ s, E i * X = 0 ∧ X * E i = 0) ∧
      ρ^6 * ((∑ i ∈ s, (E i).trace.re) - (∑ i ∈ t, (E i).trace.re)) ≤
        8 * ‖F (F X)-F X‖^2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ i ∈ s, ∀ j ∈ s, ¬testEdge F ρ (E i) (E j)
    · exact ⟨s,0,Subset.rfl,h,by simpa using (Projection.one (n:=n)).pos,
        by simp,by simp⟩
    push_neg at h
    obtain ⟨i,hi,j,hj,hle,X,hx,hl,hr,hd⟩ := h
    let r := (s.erase i).erase j
    have hs : r ⊂ s := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
    obtain ⟨t,Y,ht,hg,hy,hsup,hcost⟩ := ih r hs
    have hL := (hsup i (by simp [r])).1
    have hR := (hsup j (by simp [r])).2
    refine ⟨t,X+Y,Subset.trans ht hs.1,hg,
      sum_contractive (hp i) (hp j) hx hl hr hy hL hR,?_,?_⟩
    · intro k hk
      obtain ⟨h1,h2⟩ := hsup k (fun hm => hk (hs.1 hm))
      have h3 : E k * X=0 := by
        calc
          _ = E k * (E i * X) := by rw [hl]
          _ = 0 := by rw [← Matrix.mul_assoc,ho k i (by rintro rfl;exact hk hi),Matrix.zero_mul]
      have h4 : X * E k=0 := by
        calc
          _ = (X*E j) * E k := by rw [hr]
          _ = 0 := by rw [Matrix.mul_assoc,ho j k (by rintro rfl;exact hk hj),Matrix.mul_zero]
      rw [Matrix.mul_add,Matrix.add_mul,h1,h2,h3,h4,zero_add]
      exact ⟨rfl,rfl⟩
    · have he : (∑ k ∈ s, (E k).trace.re) - (∑ k ∈ r, (E k).trace.re) ≤
          2*(E j).trace.re := by
        have hh := add_sum_erase s (fun k => (E k).trace.re) hi
        by_cases hji : j=i
        · subst j
          simp only [r,erase_idem]
          linarith only [hh,(hp i).tr_nonneg]
        · have hh' := add_sum_erase (s.erase i) (fun k => (E k).trace.re)
            (mem_erase.mpr ⟨hji,hj⟩)
          unfold r
          linarith only [hh,hh',hle]
      rw [sum_defect_sq (hp i) hl hL (hf i)]
      linarith only [hcost,hd,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ρ^6)]

theorem discard_bound [DecidableEq I] (hp : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hs : ∑ i, E i = 1)
    (hf : ∀ i Z, F (E i*Z)=E i*F Z) (hr : 0 < ρ)
    (hc : ∀ X : Matrix n n ℂ, (1-Xᴴ*X).PosSemidef →
      ‖F (F X)-F X‖^2 ≤ ρ^8*Fintype.card n) :
    ∃ t : Finset I, (∀ i ∈ t, ∀ j ∈ t, ¬testEdge F ρ (E i) (E j)) ∧
      (1-∑ i ∈ t, E i).trace.re ≤ 8*ρ^2 * Fintype.card n := by
  obtain ⟨t,X,_,hg,hx,_,hd⟩ := remove_edges hp ho hf ρ univ
  refine ⟨t,hg,?_⟩
  rw [trace_sub,Complex.sub_re,← hs,trace_sum,trace_sum,Complex.re_sum,Complex.re_sum]
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < ρ^6)).mp
  linarith only [hd,hc X hx]

end LinearTest.Internal.Improvement
