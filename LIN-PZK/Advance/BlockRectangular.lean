import Advance.BlockStrip
import Advance.RankInterface

/-! # From ALT (5.1) to (5.5) and (5.6) on the same matrix domain -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}

variable {Q A W : Matrix n n ℂ} {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
  {σ μ ρ : ℝ}
attribute [local instance] Matrix.frobeniusNormedSpace

open Center

/-- Consequences for a rectangular corner with the larger projection
on the right. The opposite orientation is recovered by adjunction. -/
def PolarControl (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ)
    (P Q : Matrix n n ℂ) : Prop :=
  ∀ (μ : ℝ) (V : Matrix n n ℂ), P*V=V → V*Q=V → ‖V‖^2=Q.trace.re →
    F V=μ • V → 1-ρ ≤ μ →
      (1-2*ρ)*Q.trace.re ≤ P.trace.re ∧
      ∃ X : Matrix n n ℂ, X*Xᴴ=P ∧ P*X=X ∧ X*Q=X ∧
        (1-Xᴴ*X).PosSemidef ∧ ‖V-X‖^2 ≤ 4*ρ*Q.trace.re

/-- The same partition and same retained subset work for all rectangles
and all real eigenvalues, including degenerate eigenvalues. -/
def RectangularBlocks (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (E : I → Matrix n n ℂ) (t : Finset I),
    (∀ i, Projection (E i)) ∧ (∀ i, E i ≠ 0) ∧
    (∀ i j, i ≠ j → E i * E j = 0) ∧ (∑ i, E i) = 1 ∧
    (∀ i j A, F (E i * A * E j) = E i * F A * E j) ∧
    (∀ i A, E i * A = A → A * E i = A →
      ‖F A - (A.trace / (E i).trace) • E i‖ ≤ ρ^4 * ‖A‖) ∧
    (1-∑ i ∈ t, E i).trace.re ≤ 8*ρ^2 * Fintype.card n ∧
    (∀ i ∈ t, ∀ j ∈ t, ∀ (μ : ℝ) (V : Matrix n n ℂ),
      E i*V=V → V*E j=V → V ≠ 0 → F V=μ • V →
        |μ| ≤ ρ ∨ 1-ρ ≤ μ ∧ μ ≤ 1) ∧
    ∀ i j, (E i).trace.re ≤ (E j).trace.re → PolarControl F ρ (E i) (E j)

theorem scalar_rectangles [Nonempty n]
    (h : ScalarBlocks F σ) (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ*A) - (F A)ᴴ*F A).PosSemidef)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hσ : σ ≤ ρ^4)
    (hid : ∀ A, OpBound A 1 → delta (F A) (F (F A)) ≤ ρ^4) :
    RectangularBlocks F ρ := by
  classical
  obtain ⟨I,hI,E,hp,hn,ho,hu,hb,hd⟩ := h
  have hL (i : I) (Z : Matrix n n ℂ) : F (E i*Z)=E i*F Z := by
    calc
      _ = F (E i*Z*(∑ j, E j)) := by rw [hu,Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum,map_sum]
        simp only [hb,← Matrix.mul_sum,hu,Matrix.mul_one]
  have hd' (A : Matrix n n ℂ) (ha : (1-Aᴴ*A).PosSemidef) :
      ‖F (F A)-F A‖^2 ≤ ρ^8*Fintype.card n := by
    have hA : OpBound A 1 := fun X => by rw [one_mul];exact contract_left ha X
    have hh := pow_le_pow_left₀ (by unfold delta;positivity) (hid A hA) 2
    rw [delta_sq,norm_sub_rev,div_le_iff₀ (by positivity : 0 < (Fintype.card n : ℝ))] at hh
    linarith only [hh]
  obtain ⟨t,ht,hc⟩ := discard_bound hp ho hu hL hρ hd'
  refine ⟨I,hI,E,t,hp,hn,ho,hu,hb,fun i A hl hr => (hd i A hl hr).trans
    (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)),hc,
    fun i hi j hj _ _ => spectral_strip hp hn hf hs hd hρ hρ' hσ ht hi hj,?_⟩
  intro i j hle μ V hl hr hnorm he hm
  obtain ⟨h1,h2⟩ := rectangular_moments (hp i) (hp j) hl hr hnorm
    (zero_lt_one.trans_le ((hp j).tr_ge_one (hn j))) (hs V) he (hd j)
  have hσ' : σ ≤ ρ^2 := hσ.trans (pow_le_pow_of_le_one hρ.le (by linarith only [hρ']) (by decide))
  exact high_polar (hp i) (hp j) hle hl hr hnorm h1 h2 hρ hρ' hσ' hm

end LinearTest.Internal.Improvement
