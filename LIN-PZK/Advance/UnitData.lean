import Advance.RankDiagonal

/-! Coherent matrix units and the approximation on retained rectangles. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {E : I → Matrix n n ℂ} {t : Finset I}
  {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δ : ℝ}
  {R : I → I → Prop} {W : I → I → Matrix n n ℂ}

def lineProjection (W X : Matrix n n ℂ) :=
  ((Wᴴ * X).trace / (Wᴴ * W).trace) • W

structure InexactUnits (E : I → Matrix n n ℂ) (t : Finset I)
    (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (δ : ℝ)
    (R : I → I → Prop) (W : I → I → Matrix n n ℂ) : Prop where
  bimod : ∀ i j A, H (E i*A*E j) = E i * H A * E j
  retain : ∀ i j, R i j → i ∈ t ∧ j ∈ t
  refl : ∀ i ∈ t, R i i
  zero : ∀ i j, ¬ R i j → W i j = 0
  left : ∀ i j, E i * W i j = W i j
  right : ∀ i j, W i j * E j = W i j
  adj : ∀ i j, (W i j)ᴴ = W j i
  mul : ∀ i j k, R i j → R j k → W i j * W j k = W i k
  loss : (1 - ∑ i, W i i).trace.re ≤ δ * Fintype.card n
  approx : ∀ i ∈ t, ∀ j ∈ t, ∀ A, E i*A = A → A*E j = A →
    ‖H A - lineProjection (W i j) A‖ ≤ δ * ‖A‖

end LinearTest.Internal.Improvement
