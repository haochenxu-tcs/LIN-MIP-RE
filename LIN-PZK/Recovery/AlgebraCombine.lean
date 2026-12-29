import Recovery.AlgebraSchedule

/-! # Composition of the resolvent and orthogonalization estimates -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder

variable {J n : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {g : ℝ} {f q : ℕ → Matrix n n ℂ} {k : ℕ}

theorem low_mono {X : Matrix n n ℂ} (hx : X.PosSemidef) {a b : ℝ} (h : a ≤ b) :
    lowCount hx a ≤ lowCount hx b := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans h⟩

theorem fin_total (u : J → unitaryGroup n ℂ) (k : ℕ) (q : ℕ → Matrix n n ℂ) :
    totalDefect u (fun i : Fin k => q i) =
      (∑ i ∈ range k, boundary u (q i)) / Fintype.card n := by
  unfold totalDefect
  simp only [defect_raw,← boundary_raw,← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i => boundary u (q i))]

theorem fin_deficiency (hq : ∀ i < k, Projection (q i)) :
    deficiency (positive_sum (q:=fun i : Fin k => q i) (fun i => hq i i.isLt)) =
      deficiency (stack_proj hq) := by
  have he {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) (h : A=B) :
      deficiency ha = deficiency hb := by cases h;rfl
  exact he _ _ (Fin.sum_univ_eq_sum_range q k)

theorem rank_transfer {I : Type} [Fintype I] {X Y : I → Matrix n n ℂ}
    (hv : Orthogonalizes X Y) (i : I) : (initialProj Y i).rank ≤ (X i).rank := by
  have he : (initialProj Y i).rank = (Y i * (Y i)ᴴ).rank := by
    apply Nat.cast_injective (R:=ℝ)
    rw [← (hv.initial i).trace_rank,← (hv.target i).trace_rank,initialProj,trace_mul_comm]
  rw [he]
  exact (congrArg Matrix.rank (hv.sub i).symm).le.trans (rank_mul_le_right _ _)

theorem combine (hf : ∀ i < k+1, Projection (f i))
    (hsize : (stack f (k+1)).trace.re ≤ 3 * Fintype.card n)
    (u : J → unitaryGroup n ℂ) (hg : 0 < g) (hg' : g ≤ 1)
    (henergy : (∑ i ∈ range (k+1), boundary u (f i)) ≤ g^16 * Fintype.card n)
    {t : ℝ} (ht : 1 ≤ t) (hlevel : 13061 * g^2 ≤ Real.exp (-(48*t))) :
    ∃ (V : Fin k → Matrix n n ℂ) (X : Fin k → Matrix n n ℂ), Orthogonalizes X V ∧
      (∀ i, (initialProj V i).rank ≤ (f (i.val+1)).rank) ∧
      totalDefect u V ≤ 108 / Real.sqrt t ∧
      (∑ i : Fin k, (stack f (i.val+1) * stack f (i.val+1) * (V i * (V i)ᴴ)).trace.re) ≤ 3*g * Fintype.card n ∧
      (1-∑ i, initialProj V i).trace.re ≤
        (f 0).trace.re + lowCount (stack_proj hf) g +
          7*g * Fintype.card n + 3 / Real.sqrt t * Fintype.card n := by
  obtain ⟨q,hq,hr,he,hw,hc⟩ := select_family hg hg' hf hsize u henergy
  let X := fun i : Fin k => q i.val
  have hx : ∀ i, Projection (X i) := fun i => hq i i.isLt
  have hs : (∑ i, (X i).trace.re) ≤ 3 * Fintype.card n := by
    refine le_trans ?_ (tail_trace hf hsize)
    rw [← Fin.sum_univ_eq_sum_range (fun i => (f (i+1)).trace.re)]
    apply sum_le_sum
    intro i _
    rw [(hx i).trace_rank,(hf _ (Nat.succ_lt_succ i.isLt)).trace_rank]
    exact Nat.cast_le.mpr (hr i i.isLt)
  have hbd : totalDefect u X ≤ Real.exp (-(48*t)) := by
    refine le_trans ?_ hlevel
    rw [show X=(fun i : Fin k => q i) from rfl,fin_total u k q]
    rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card n)).eq_or_lt with h0|h0
    · rw [← h0,div_zero];positivity
    exact (div_le_iff₀ h0).mpr he
  obtain ⟨V,hV,hd,h1,_⟩ := orthogonalize_exp hx hs u hbd ht
  refine ⟨V,X,hV,fun i => (rank_transfer hV i).trans (hr i i.isLt),h1,?_,?_⟩
  · refine le_trans ?_ hw
    rw [← Fin.sum_univ_eq_sum_range (fun i => (stack f (i+1) * stack f (i+1) * q i).trace.re)]
    refine sum_le_sum fun i _ => ?_
    have hp := (hV.target i).sub (hx i) (hV.sub i)
    have hst := stack_proj (k:=i.val+1) (f:=f) fun j hj =>
      hf j (lt_trans hj (Nat.succ_lt_succ i.isLt))
    have hl := tr_prod_pos (psd_sq hst) hp.pos
    rw [Matrix.mul_sub,trace_sub,Complex.sub_re] at hl
    exact sub_nonneg.mp hl
  · refine hd.trans (add_le_add ?_ le_rfl)
    exact (fin_deficiency hq).le.trans hc

end LinearTest.Internal.Improvement
