import Recovery.AlgebraSquare

/-! # Resolvent selection (Alekseev–Liu–Thom, Lemma 3.3)

Index zero represents the complementary projection 1-e, and the tail
contains the k input projections. Energies and traces here are raw
sums. In particular a normalized energy of γ^16 means a raw energy of
at most γ^16 times the dimension. No orthogonality is required of f.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder

variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {g : ℝ} {f : ℕ → Matrix n n ℂ} {k : ℕ}

def Selected (v : J → unitaryGroup n ℂ) (g : ℝ) (f : ℕ → Matrix n n ℂ)
    (i : ℕ) (Q L : Matrix n n ℂ) : Prop :=
  Projection Q ∧ Q.rank ≤ (f (i+1)).rank ∧
    g^4 * boundary v Q ≤ boundary v (tail g f i) + g^6/4 * (f (i+1)).trace.re ∧
    (stack f (i+1) * stack f (i+1) * Q).trace.re ≤ g * (f (i+1)).trace.re ∧
    L.PosSemidef ∧ (Q+L-tail g f i).PosSemidef ∧ L.trace.re ≤ 2*g * (f (i+1)).trace.re

theorem select_one (hg : 0 < g) (hg' : g ≤ 1) (hf : ∀ i < k+1, Projection (f i))
    (v : J → unitaryGroup n ℂ) (i : ℕ) (hi : i < k) :
    ∃ Q L, Selected v g f i Q L := by
  have hp := hf (i+1) (Nat.succ_lt_succ hi)
  obtain ⟨hx,hu,hr,_⟩ := (Lower.parts (by positivity : 0 < g^2)
    (pow_le_one₀ (n:=2) hg.le hg') hf).2 (i+1) (Nat.succ_lt_succ hi)
  obtain ⟨Q,L,hq,hr',he,hc,hl,hd,ht⟩ := support_cut (lazy_channel v) hx hu hg
  have hm : ((tail g f i).rank : ℝ) ≤ (f (i+1)).trace.re := by
    rw [hp.trace_rank]
    exact Nat.cast_le.mpr hr
  refine ⟨Q,L,hq,hr'.trans hr,he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (by positivity))),?_,hl,hd,
    ht.trans (mul_le_mul_of_nonneg_left hm (by positivity))⟩
  have hs := stack_proj (k:=i+1) fun j hj => hf j (Nat.lt_trans hj (Nat.succ_lt_succ hi))
  have hb' := piece_square (by positivity : 0 < g^2)
    (pow_le_one₀ (n:=2) hg.le hg') hf (i+1) (Nat.succ_lt_succ hi)
  have h := tr_prod_pos (psd_sq hs) hc
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,Complex.sub_re,
    Complex.smul_re,smul_eq_mul] at h
  apply (mul_le_mul_iff_of_pos_left hg).mp
  rw [← mul_assoc,← sq g]
  exact (sub_nonneg.mp h).trans hb'

theorem select_family (hg : 0 < g) (hg' : g ≤ 1)
    (hf : ∀ i < k+1, Projection (f i))
    (hs : (stack f (k+1)).trace.re ≤ 3 * Fintype.card n)
    (v : J → unitaryGroup n ℂ)
    (he : (∑ i ∈ range (k+1), boundary v (f i)) ≤ g^16 * Fintype.card n) :
    ∃ (q : ℕ → Matrix n n ℂ) (hq : ∀ i < k, Projection (q i)),
      (∀ i < k, (q i).rank ≤ (f (i+1)).rank) ∧
      (∑ i ∈ range k, boundary v (q i)) ≤ 13061 * g^2 * Fintype.card n ∧
      (∑ i ∈ range k, (stack f (i+1) * stack f (i+1) * q i).trace.re) ≤ 3*g * Fintype.card n ∧
      deficiency (stack_proj hq) ≤
        (f 0).trace.re + lowCount (stack_proj hf) g + 7*g * Fintype.card n := by
  have hall (i : ℕ) : ∃ Q L, i < k → Selected v g f i Q L := by
    by_cases hi : i < k
    · obtain ⟨Q,L,h⟩ := select_one hg hg' hf v i hi
      exact ⟨Q,L,fun _ => h⟩
    · exact ⟨0,0,fun h => False.elim (hi h)⟩
  choose q l h using hall
  have hq : ∀ i < k, Projection (q i) := fun i hi => (h i hi).1
  have ht := tail_trace hf hs
  refine ⟨q,hq,fun i hi => (h i hi).2.1,?_,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < g^4)).mp
    have h1 := sum_le_sum (s:=range k) (fun i hi => (h i (mem_range.mp hi)).2.2.1)
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h1
    linarith only [h1,tail_energy hg hg' hf v he,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ g^6),
      mul_nonneg (by positivity : 0 ≤ g^6) (Nat.cast_nonneg (α:=ℝ) (Fintype.card n))]
  · have h1 := sum_le_sum (s:=range k) (fun i hi => (h i (mem_range.mp hi)).2.2.2.1)
    rw [← Finset.mul_sum] at h1
    linarith only [h1,mul_le_mul_of_nonneg_left ht hg.le]
  · obtain ⟨hc,hc'⟩ := tail_total hg hf
    have hL := stack_pos (f:=l) (k:=k) fun i hi => (h i hi).2.2.2.2.1
    have hD : (stack q k + stack l k - stack (tail g f) k).PosSemidef := by
      have hp := stack_pos (f:=fun i => q i + l i - tail g f i) (k:=k)
        fun i hi => (h i hi).2.2.2.2.2.1
      simpa only [stack,sum_sub_distrib,sum_add_distrib] using hp
    have h1 := sum_le_sum (s:=range k) (fun i hi => (h i (mem_range.mp hi)).2.2.2.2.2.2)
    rw [← Finset.mul_sum,← Complex.re_sum,← trace_sum] at h1
    change (stack l k).trace.re ≤ _ at h1
    have hp : (stack q k + ((1 - stack (tail g f) k) + stack l k) - 1).PosSemidef := by
      convert hD using 1
      abel
    refine (deficiency_le (stack_proj hq) (hc.add hL) hp).trans ?_
    rw [trace_add,Complex.add_re]
    linarith only [h1,hc',mul_le_mul_of_nonneg_left ht hg.le]

end LinearTest.Internal.Improvement
