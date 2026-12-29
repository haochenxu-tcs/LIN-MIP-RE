import LinearTest.HilbertSchmidt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-!
# The trace-symmetric positive maps in P Lemma L.1

All energies in the intermediate lemmas use the ordinary trace.
-/

noncomputable section
namespace LinearTest.Cheeger
open Matrix
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n]

structure Channel (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop where
  positive : ∀ x, x.PosSemidef → (H x).PosSemidef
  unital : H 1 = 1
  trace : ∀ x, (H x).trace = x.trace
  adjoint : ∀ x y, (xᴴ * H y).trace = ((H x)ᴴ * y).trace

def energy (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (x : Matrix n n ℂ) : ℝ :=
  (xᴴ * (x - H x)).trace.re

def variance (x : Matrix n n ℂ) : ℝ :=
  ‖x‖^2 - ‖x.trace‖^2 / Fintype.card n

variable {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

private theorem symm_map (h : Channel H) (x : Matrix n n ℂ) :
    (H x)ᴴ + (H xᴴ)ᴴ = H x + H xᴴ := by
  have hf (y : Matrix n n ℂ) : (H (yᴴ * y))ᴴ = H (yᴴ * y) :=
    (h.positive _ (posSemidef_conjTranspose_mul_self y)).isHermitian
  have ht := hf (1 + x)
  rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, map_add, map_add, map_add, h.unital, conjTranspose_add, conjTranspose_add,
    conjTranspose_add, conjTranspose_one, hf] at ht
  have hg := show (1 : Matrix n n ℂ) + ((H x)ᴴ + (H xᴴ)ᴴ) + H (xᴴ * x) =
      1 + (H x + H xᴴ) + H (xᴴ * x) by simpa only [add_assoc] using ht
  exact add_left_cancel (add_right_cancel hg)

/-- Positivity already implies preservation of adjoints. -/
theorem Channel.map_star (h : Channel H) (x : Matrix n n ℂ) : H xᴴ = (H x)ᴴ := by
  have hs := symm_map h x
  have hd := symm_map h (Complex.I • x)
  simp only [conjTranspose_smul, map_smul, Complex.star_def, Complex.conj_I,
    map_neg, neg_smul, conjTranspose_neg, neg_neg] at hd
  have hv : -(H x)ᴴ + (H xᴴ)ᴴ = H x + -(H xᴴ) := by
    apply (smul_right_injective _ Complex.I_ne_zero)
    simpa only [smul_add, smul_neg] using hd
  have he : H xᴴ + H xᴴ = (H x)ᴴ + (H x)ᴴ := by
    calc
      _ = (H x + H xᴴ) - (H x + -(H xᴴ)) := by abel
      _ = ((H x)ᴴ + (H xᴴ)ᴴ) - (-(H x)ᴴ + (H xᴴ)ᴴ) := by rw [hs, hv]
      _ = _ := by abel
  apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
  simp only [two_smul, he]

end LinearTest.Cheeger
