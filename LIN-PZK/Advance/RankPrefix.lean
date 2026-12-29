import Advance.RankCandidate
import Advance.RankGain

/-! The greedy low-boundary algorithm with a bounded rank budget. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

variable {k : ℕ} {f : ℕ → Matrix n n ℂ} {u : J → unitaryGroup n ℂ}

structure RankPrefix (u : J → unitaryGroup n ℂ) (κ α : ℝ)
    (R : Matrix n n ℂ) (k : ℕ) (f : ℕ → Matrix n n ℂ) : Prop where
  proj : ∀ i < k+1, Projection (f i)
  base : f 0 = 1-R
  big : (stack f (k+1) - (1-R)).PosSemidef
  steps : (k : ℝ) ≤ (stack f (k+1)).trace.re - (1-R).trace.re
  size : 3/8 * ((stack f (k+1)).trace.re - (1-R).trace.re) ≤ rankPot (stack f (k+1))
  energy : (∑ i ∈ range (k+1), boundary u (f i)) ≤ (1-R).trace.re +
    3*α * ((stack f (k+1)).trace.re - (1-R).trace.re)
  gap : ∀ i : Fin k,
    RankGap u κ (lowProjection (before_pos proj i) (κ/512)) (f (i.val+1)).rank

theorem RankPrefix.start (u : J → unitaryGroup n ℂ) (κ α : ℝ) (hr : Projection R) :
    RankPrefix u κ α R 0 (fun _ => 1-R) := by
  have hf := hr.sub Projection.one (Matrix.mul_one _)
  refine ⟨fun _ _ => hf,rfl,?_,?_,?_,?_,fun i => Fin.elim0 i⟩
  · simpa [stack] using (PosSemidef.zero (n:=n) (R:=ℂ))
  · simp [stack]
  · simpa [stack] using rankPot_pos hf.pos
  · have h := rank_boundary_bound u (1-R)
    rw [hf.normSq] at h
    simpa [stack] using h

private theorem rank_low_eq {X Y : Matrix n n ℂ} (h : X=Y)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (t : ℝ) :
    lowProjection hx t = lowProjection hy t := by subst Y;rfl

theorem RankPrefix.extend [Nonempty n] (p : RankPrefix u κ α R k f)
    (h : Improved u κ α R) (hk : 0 < κ) (hk' : κ ≤ 1) (ha : 0 ≤ α)
    (hex : ∃ P, RankCandidate u κ (lowProjection (stack_proj p.proj) (κ/512)) P) :
    ∃ g, RankPrefix u κ α R (k+1) g := by
  obtain ⟨F,hf,ht,hg,ho,he⟩ := rank_step (stack_proj p.proj) h hk hk' ha p.big hex
  let g := Function.update f (k+1) F
  have hg0 (i : ℕ) (hi : i < k+1) : g i=f i := Function.update_of_ne hi.ne _ _
  have hg1 : g (k+1)=F := Function.update_self _ _ _
  have hs (m : ℕ) (hm : m ≤ k+1) : stack g m=stack f m :=
    sum_congr rfl fun i hi => hg0 i (lt_of_lt_of_le (mem_range.mp hi) hm)
  have hs' : stack g (k+1+1)=stack f (k+1)+F := by
    unfold stack
    rw [sum_range_succ,hg1,show ∑ i ∈ range (k+1), g i = stack f (k+1) from hs _ le_rfl]
    rfl
  have hgp (i : ℕ) (hi : i < k+1+1) : Projection (g i) := by
    by_cases heq : i=k+1
    · rw [heq,hg1]; exact hf
    · have hlt : i < k+1 := by omega
      rw [hg0 i hlt]
      exact p.proj i hlt
  refine ⟨g,hgp,(hg0 0 (Nat.zero_lt_succ k)).trans p.base,?_,?_,?_,?_,?_⟩
  · rw [hs',add_sub_right_comm]
    exact p.big.add hf.pos
  · rw [hs',trace_add,Complex.add_re,Nat.cast_succ]
    linarith only [p.steps,ht]
  · rw [hs',trace_add,Complex.add_re]
    linarith only [p.size,rankPot_gain (stack_proj p.proj) hk' hf ho]
  · have hb : (∑ i ∈ range (k+1), boundary u (g i)) =
        ∑ i ∈ range (k+1), boundary u (f i) :=
      sum_congr rfl fun i hi => congrArg (boundary u) (hg0 i (mem_range.mp hi))
    rw [sum_range_succ,hb,hg1,hs',trace_add,Complex.add_re]
    linarith only [p.energy,he]
  · intro i
    by_cases hi : i.val=k
    · have ht' : stack g (i.val+1)=stack f (k+1) := by rw [hi,hs _ le_rfl]
      rw [rank_low_eq ht' _ (stack_proj p.proj),hi,hg1]
      exact hg
    · have hlt : i.val < k := by omega
      let j : Fin k := ⟨i.val,hlt⟩
      have ht' := hs (i.val+1) (by omega)
      rw [rank_low_eq ht' _ (before_pos p.proj j),hg0 _ (by omega)]
      exact p.gap j

omit [Nonempty J] in
theorem RankPrefix.budget (p : RankPrefix u κ α R k f) :
    3/8 * ((stack f (k+1)).trace.re - (1-R).trace.re) ≤ Fintype.card n :=
  p.size.trans (rankPot_le (stack_proj p.proj))

/-- Termination by contradiction to the trace budget at length 3d+1. -/
theorem rank_terminate [Nonempty n] (h : Improved u κ α R)
    (hk : 0 < κ) (hk' : κ ≤ 1) (ha : 0 ≤ α) :
    ∃ k f, ∃ p : RankPrefix u κ α R k f,
      ¬ ∃ P, RankCandidate u κ (lowProjection (stack_proj p.proj) (κ/512)) P := by
  by_contra! hfail
  have hex (m : ℕ) : ∃ f, RankPrefix u κ α R m f := by
    induction m with
    | zero => exact ⟨_,RankPrefix.start u κ α h.1⟩
    | succ m ih =>
      obtain ⟨g,hg⟩ := ih
      exact hg.extend h hk hk' ha (hfail m g hg)
  obtain ⟨g,hg⟩ := hex (3 * Fintype.card n + 1)
  have hstep := hg.steps
  push_cast at hstep
  linarith only [hstep,hg.budget,Nat.cast_nonneg (α:=ℝ) (Fintype.card n)]

end LinearTest.Internal.Improvement
