import Advance.BlockFinal

/-! # High-eigenvalue relation on rectangles -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}


def HighPair (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ)
    (P Q : Matrix n n ℂ) : Prop :=
  ∃ (V : Matrix n n ℂ) (μ : ℝ), P*V=V ∧ V*Q=V ∧ V ≠ 0 ∧ F V=μ • V ∧ 1-ρ ≤ μ

theorem HighPair.symm (hf : Channel F) (hp : Projection P) (hq : Projection Q)
    (h : HighPair F ρ P Q) : HighPair F ρ Q P := by
  obtain ⟨V,a,h1,h2,hn,he,hm⟩ := h
  refine ⟨Vᴴ,a,?_,?_,?_,?_,hm⟩
  · simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose h2
  · simpa only [conjTranspose_mul,hp.herm] using congrArg conjTranspose h1
  · intro hz
    exact hn (by simpa using congrArg conjTranspose hz)
  · rw [hf.map_star,he,conjTranspose_smul,star_trivial]

end LinearTest.Internal.Improvement
