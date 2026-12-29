import Advance.BlockJensen
import Advance.BlockCheeger

/-! # ALT Lemma 4.2 with the residual corner split into rank-one blocks

All blocks, including the residual rank-one blocks, satisfy the same
scalar gap. The edit cost uses raw Frobenius units divided by four
times the cardinality of J × Bool.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


theorem prune_double [DecidableEq I] {P : I → Matrix n n ℂ}
    {w : J → unitaryGroup n ℂ} {ξ : I → ℝ} {a : ℝ}
    (ha : 0 < a)
    (hp : ∀ i, Projection (P i)) (ho : ∀ i j, i ≠ j → P i * P j = 0)
    (hw : ∀ j i, Commute (w j).val (P i))
    (hξ : ∀ i, 0 ≤ ξ i)
    (he : ∀ i, ∀ X, Projection X → P i*X=X → 2*X.rank ≤ (P i).rank →
      a * X.trace.re ≤ boundary w X + ξ i) :
    ∃ (L : Type) (_ : Fintype L) (E : L → Matrix n n ℂ)
      (v : J × Bool → unitaryGroup n ℂ),
      (∀ i, Projection (E i)) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∑ i, E i) = 1 ∧
      (∀ j i, Commute (v j).val (E i)) ∧
      raw (fun j : J × Bool => w j.1) v 1 ≤
        (∑ i, ξ i)/8 + (1-∑ i, P i).trace.re + 16*(∑ i, ξ i)/a ∧
      ∀ i X, E i * X = X → X * E i = X →
        (a/16)^2 * ‖X - (X.trace / (E i).trace) • E i‖^2 ≤ boundary v X := by
  classical
  obtain ⟨L,hL,E,hE,hD,hT,hd,hcut⟩ := prune_partition ha hp ho hw hξ he
  obtain ⟨v,hv,hm,heq⟩ := midpoint_family hE hD hT w
  refine ⟨L,hL,E,v,hE,hD,hT,hv,heq.le.trans hd,fun i =>
    ambient_gap v (by positivity : 0 < a/16) (hE i) (fun j => hv j i) ?_⟩
  intro X hx hi hr
  have hi' : X * E i=X := by
    simpa only [conjTranspose_mul,hx.herm,(hE i).herm] using congrArg conjTranspose hi
  exact (hcut i X hx hi hr).trans (compressed_le_midpoint
    (fun j => hv j i) (fun j => hm j i) hi hi')

end LinearTest.Internal.Improvement
