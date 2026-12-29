import Advance.BlockRefine

/-! # A partition with a true half-rank bound in its compressed corners -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


theorem prune_partition [DecidableEq I] {P : I → Matrix n n ℂ}
    {w : J → unitaryGroup n ℂ} {ξ : I → ℝ} {a : ℝ}
    (ha : 0 < a)
    (hp : ∀ i, Projection (P i)) (ho : ∀ i j, i ≠ j → P i * P j = 0)
    (hw : ∀ j i, Commute (w j).val (P i))
    (hξ : ∀ i, 0 ≤ ξ i)
    (he : ∀ i, ∀ X, Projection X → P i*X=X → 2*X.rank ≤ (P i).rank →
      a * X.trace.re ≤ boundary w X + ξ i) :
    ∃ (L : Type) (_ : Fintype L) (E : L → Matrix n n ℂ),
      (∀ i, Projection (E i)) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∑ i, E i) = 1 ∧
      (∑ i, boundary w (E i)) ≤ (∑ i, ξ i)/8 + (1-∑ i, P i).trace.re + 16*(∑ i, ξ i)/a ∧
      ∀ i, ∀ X, Projection X → E i*X=X → 2*X.rank ≤ (E i).rank →
        a/16 * X.trace.re ≤ compressedBoundary w (E i) X := by
  classical
  choose Q hq hi ht hb hc using fun i =>
    prune_one (hp i) (fun j => hw j i) ha (hξ i) (he i)
  have horth (i j) (hne : i ≠ j) : Q i * Q j=0 := by
    have h1 : P i * Q j=0 := by
      calc
        _ = P i * (P j * Q j) := by rw [(hq j).reverse (hp j) (hi j)]
        _ = 0 := by rw [← Matrix.mul_assoc,ho i j hne,Matrix.zero_mul]
    calc
      _ = (Q i * P i) * Q j := by rw [hi]
      _ = 0 := by rw [Matrix.mul_assoc,h1,Matrix.mul_zero]
  obtain ⟨L,hL,E,hE,hD,hT,hd,hcut⟩ := complete_family hq horth hc
  refine ⟨L,hL,E,hE,hD,hT,hd.trans ?_,hcut⟩
  have hb' := sum_le_sum (s:=univ) fun i _ => hb i
  rw [← Finset.sum_div] at hb'
  have ht' := sum_le_sum (s:=univ) fun i _ => ht i
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_sub_distrib,← Complex.re_sum,
    ← Complex.re_sum,← trace_sum,← trace_sum,mul_comm a,← le_div_iff₀ ha] at ht'
  rw [trace_sub,trace_sub,Complex.sub_re,Complex.sub_re]
  linarith only [hb',ht']

end LinearTest.Internal.Improvement
