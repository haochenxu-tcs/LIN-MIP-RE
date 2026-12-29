import Advance.BlockFamily

/-! # ALT Theorem 4.3 to the half-rank bound (4.13)

The rank lower bound on the original corners, at coefficient a, is
a separate input. Its conclusion holds on the edited family at a/4
up to one summable error per block. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


theorem corrected_expanding [Nonempty n] {k : ℕ} {f : ℕ → Matrix n n ℂ} {η κ a : ℝ}
    (u : J → unitaryGroup n ℂ)
    (hf : ∀ i < k+1, Projection (f i))
    (hsize : (stack f (k+1)).trace.re ≤ 3 * Fintype.card n)
    (hp : 0 < η) (hs : η ≤ 1/32)
    (henergy : (∑ i ∈ range (k+1), boundary u (f i)) ≤
      Real.exp (-(η^4)⁻¹) * Fintype.card n)
    (hlow : (f 0).trace.re + lowCount (stack_proj hf) η ≤ η * Fintype.card n)
    (hκ : 0 < κ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hmin : ∀ i : Fin k, ∀ X, Projection X →
      lowProjection (before_pos hf i) (κ/512)*X=X →
      2*X.rank ≤ (f (i.val+1)).rank → a * X.trace.re ≤ boundary u X) :
    ∃ (P : Fin k → Matrix n n ℂ) (w : J → unitaryGroup n ℂ) (ξ : Fin k → ℝ),
      (∀ i, Projection (P i)) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      Projection (1-∑ i, P i) ∧
      (1-∑ i, P i).trace.re ≤ 11*η * Fintype.card n ∧
      (∀ j i, Commute (w j).val (P i)) ∧
      defect u w 1 ≤ 27648 * η^2 ∧
      (∀ i, 0 ≤ ξ i) ∧
      (∑ i, ξ i) ≤ (248832 * η^2 + 6*η / (κ/512)^2) * Fintype.card n ∧
      ∀ i, ∀ X, Projection X → P i*X=X → 2*X.rank ≤ (P i).rank →
        a/4 * X.trace.re ≤ boundary w X + ξ i := by
  obtain ⟨V,w,hi,_,ho,hr,hV,_,_,h0,htr,hw,_,hd,hl⟩ :=
    corrected_reducing u hf hsize hp hs henergy hlow
  let b := fun i : Fin k => lowProjection (before_pos hf i) (κ/512)
  have hb (i) : Projection (b i) := low_projection _ _
  exact ⟨initialProj V,w,fun i => blockError w u (V i) (b i),
    hi,ho,h0,htr,hw,hd,fun i => blockError_nonneg w u (V i) (hb i),
    blockError_sum (B:=b) h0 w u hV hd (hl κ hκ),
    fun i _ => half_rank_push w u ha ha' (hb i) (V:=V i) (hi i) (hr i) (hmin i)⟩

end LinearTest.Internal.Improvement
