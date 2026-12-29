import Advance.BlockRemove

/-! # Pruning one block and the whole partition in ALT Lemma 4.2

We choose a minimum rank subprojection among those retaining at least
3/8 of the original trace and satisfying (4.3). The input expansion
forces every such projection to retain at least 7/8. Consequently the
removal of any single bad half-rank cut preserves the 3/8 condition.
This avoids an explicit recursion over the sequence of cuts.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


variable {Q : Matrix n n ℂ} {w : J → unitaryGroup n ℂ} {a ξ : ℝ}

theorem reducing_complement (hw : ∀ j, Commute (w j).val P) (Q : Matrix n n ℂ) :
    boundary w (P-Q) = boundary w Q := by
  rw [boundary_raw,boundary_raw,raw,raw]
  congr 2
  apply sum_congr rfl
  intro j _
  have he : (w j).val*(P-Q)-(P-Q)*(w j).val = -((w j).val*Q-Q*(w j).val) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,(hw j).eq]
    abel
  rw [he,norm_neg]

theorem prune_bound (hp : Projection P) (hw : ∀ j, Commute (w j).val P)
    (ha : 0 < a) (hs : 16*ξ ≤ a*P.trace.re)
    (he : ∀ X, Projection X → P*X=X → 2*X.rank ≤ P.rank →
      a * X.trace.re ≤ boundary w X + ξ)
    (hq : Projection Q) (hi : Q*P=Q) (hr : 3*P.trace.re ≤ 8*Q.trace.re)
    (hl : boundary w Q ≤ a/16*(P.trace.re-Q.trace.re)) :
    a*(P.trace.re-Q.trace.re) ≤ 2*ξ ∧ 7*P.trace.re ≤ 8*Q.trace.re := by
  have ht : a*(P.trace.re-Q.trace.re) ≤ 2*ξ := by
    by_cases hk : 2*Q.rank ≤ P.rank
    · have h := he Q hq (hq.reverse hp hi) hk
      linarith only [h,hl,hs,mul_le_mul_of_nonneg_left hr ha.le,
        mul_nonneg ha.le hq.tr_nonneg]
    · have hc := hq.sub hp hi
      have hx : 2*(P-Q).rank ≤ P.rank := by
        have h : ((P-Q).rank : ℝ) = P.rank-(Q.rank:ℝ) := by
          rw [← hc.trace_rank,trace_sub,Complex.sub_re,hp.trace_rank,hq.trace_rank]
        have h' : (P-Q).rank+Q.rank=P.rank := by
          exact_mod_cast (eq_sub_iff_add_eq.mp h)
        omega
      have h := he (P-Q) hc
        (by rw [Matrix.mul_sub,hp.square,hq.reverse hp hi]) hx
      rw [reducing_complement hw,trace_sub,Complex.sub_re] at h
      linarith only [h,hl,mul_nonneg ha.le (sub_nonneg.mpr
        (show Q.trace.re ≤ P.trace.re by simpa using
          (show 0 ≤ (P-Q).trace.re from hc.tr_nonneg)))]
  refine ⟨ht, (mul_le_mul_iff_of_pos_left ha).mp ?_⟩
  linarith only [ht,hs]

theorem prune_one (hp : Projection P) (hw : ∀ j, Commute (w j).val P)
    (ha : 0 < a) (hξ : 0 ≤ ξ)
    (he : ∀ X, Projection X → P*X=X → 2*X.rank ≤ P.rank →
      a * X.trace.re ≤ boundary w X + ξ) :
    ∃ Q : Matrix n n ℂ, Projection Q ∧ Q*P=Q ∧
      a*(P.trace.re-Q.trace.re) ≤ 16*ξ ∧ boundary w Q ≤ ξ/8 ∧
      ∀ X, Projection X → Q*X=X → 2*X.rank ≤ Q.rank →
        a/16 * X.trace.re ≤ compressedBoundary w Q X := by
  classical
  by_cases hs : 16*ξ ≤ a*P.trace.re
  · let Good := fun k : ℕ => ∃ Q : Matrix n n ℂ, Projection Q ∧ Q*P=Q ∧ Q.rank=k ∧
      3*P.trace.re ≤ 8*Q.trace.re ∧ boundary w Q ≤ a/16*(P.trace.re-Q.trace.re)
    have hex : ∃ k, Good k := by
      refine ⟨P.rank,P,hp,hp.square,rfl,by linarith only [hp.tr_nonneg],?_⟩
      have hz : boundary w P=0 := by
        rw [boundary_raw,raw]
        simp [fun j => (hw j).eq]
      rw [hz,sub_self,mul_zero]
    obtain ⟨Q,hq,hi,hk,hr,hl⟩ := Nat.find_spec hex
    obtain ⟨ht,hg⟩ := prune_bound hp hw ha hs he hq hi hr hl
    refine ⟨Q,hq,hi,by linarith only [ht,hξ],by linarith only [hl,ht],?_⟩
    intro X hx hb hn
    by_contra! hbad
    have hxQ : X*Q=X := by
      simpa only [conjTranspose_mul,hx.herm,hq.herm] using congrArg conjTranspose hb
    have hh := remove_boundary w hq hx hxQ
    have hxtr : 2*X.trace.re ≤ Q.trace.re := by
      rw [hx.trace_rank,hq.trace_rank]
      exact_mod_cast hn
    have hg' : Good (Q-X).rank := by
      refine ⟨Q-X,hx.sub hq hxQ,?_,rfl,?_,?_⟩
      · rw [Matrix.sub_mul,hi,Projection.trans hxQ hi]
      · rw [trace_sub,Complex.sub_re]
        linarith only [hg,hxtr,hp.tr_nonneg]
      · rw [trace_sub,Complex.sub_re]
        linarith only [hh,hbad,hl]
    have hd : Q.trace.re ≤ (Q-X).trace.re := by
      rw [hq.trace_rank,(hx.sub hq hxQ).trace_rank,hk]
      exact_mod_cast Nat.find_min' hex hg'
    have hn' : 0 ≤ compressedBoundary w Q X := by
      unfold compressedBoundary
      positivity
    rw [trace_sub,Complex.sub_re] at hd
    have hm : X.trace.re ≤ 0 := by linarith only [hd]
    linarith only [hbad,hn',mul_nonpos_of_nonneg_of_nonpos ha.le hm]
  · refine ⟨0,Projection.zero,Matrix.zero_mul _,?_,?_,?_⟩
    · simp only [trace_zero,Complex.zero_re,sub_zero]
      exact le_of_not_ge hs
    · simp [boundary_raw,raw,div_nonneg hξ]
    · intro X _ hi _
      rw [Matrix.zero_mul] at hi
      rw [← hi]
      simp [compressedBoundary,bracket]

end LinearTest.Internal.Improvement
