import Recovery.AlgebraCombine

/-! # Resolvent orthogonalization, ALT Proposition 3.6

Use f 0 for the complementary projection 1-e. The first k indices after
zero are the input projections. The boundary and trace hypotheses use
unnormalized Frobenius squares and unnormalized traces. The output gives
explicit constants valid throughout the interval 0 < η ≤ 1/32.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder

variable {J n : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {η : ℝ} {f : ℕ → Matrix n n ℂ} {k : ℕ}

theorem corrected_family (u : J → unitaryGroup n ℂ)
    (hf : ∀ i < k+1, Projection (f i))
    (hsize : (stack f (k+1)).trace.re ≤ 3 * Fintype.card n)
    (hp : 0 < η) (hs : η ≤ 1/32)
    (henergy : (∑ i ∈ range (k+1), boundary u (f i)) ≤
      Real.exp (-(η^4)⁻¹) * Fintype.card n)
    (hlow : (f 0).trace.re + lowCount (stack_proj hf) η ≤ η * Fintype.card n) :
    ∃ V : Fin k → Matrix n n ℂ,
      (∀ i, Projection (initialProj V i)) ∧
      (∀ i, Projection (V i * (V i)ᴴ)) ∧
      (∀ i j, i ≠ j → initialProj V i * initialProj V j = 0) ∧
      (∀ i, (initialProj V i).rank ≤ (f (i.val+1)).rank) ∧
      totalDefect u V ≤ 3456 * η^2 ∧
      totalDefect u (initialProj V) ≤ 13824 * η^2 ∧
      (∑ i : Fin k, (stack f (i.val+1) * stack f (i.val+1) * (V i * (V i)ᴴ)).trace.re) ≤ 3*η * Fintype.card n ∧
      Projection (1-∑ i, initialProj V i) ∧
      (1-∑ i, initialProj V i).trace.re ≤ 11*η * Fintype.card n := by
  obtain ⟨g,t,hg,hgη,hg1,ht,hpow,hlevel,he,htr⟩ := scales hp hs
  rw [← hpow] at henergy
  obtain ⟨V,X,hV,hr,hb,hw,hd⟩ := combine hf hsize u hg hg1 henergy ht hlevel
  rw [he] at hb
  have hi := hV.initial_energy u
  have hge := mul_le_mul_of_nonneg_right hgη (Nat.cast_nonneg (α:=ℝ) (Fintype.card n))
  refine ⟨V,hV.initial,hV.target,hV.orthogonal,hr,hb,?_,?_,
    hV.total.sub Projection.one (Matrix.mul_one _),?_⟩
  · unfold totalDefect at hb ⊢
    linarith only [hi,hb]
  · linarith only [hw,hge]
  · have hmono : (lowCount (stack_proj hf) g : ℝ) ≤ lowCount (stack_proj hf) η :=
      Nat.cast_le.mpr (low_mono _ hgη)
    linarith only [hd,hmono,hlow,hge,
      mul_le_mul_of_nonneg_right htr (Nat.cast_nonneg (α:=ℝ) (Fintype.card n))]

end LinearTest.Internal.Improvement
