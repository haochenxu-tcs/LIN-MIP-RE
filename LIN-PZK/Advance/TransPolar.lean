import Advance.LinePair

/-! A polar witness attached to a high rectangle, with estimates in
units of either endpoint. The initial support can miss at most a
2ρ-fraction of the right endpoint, whichever endpoint is larger. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
    {P Q X : Matrix n n ℂ} {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : ℝ}

theorem HighPair.polar (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ * A) - (F A)ᴴ * F A).PosSemidef)
    (hq' : 0 < Q.trace.re) (hc : PolarControl F ρ P Q) (h : HighPair F ρ P Q) :
    (1-2*ρ) * Q.trace.re ≤ P.trace.re ∧
    ∃ X : Matrix n n ℂ, X*Xᴴ=P ∧ P*X=X ∧ X*Q=X ∧
      Cheeger.energy F X ≤ 18*ρ*Q.trace.re := by
  obtain ⟨V,μ,hl,hr,hv,he,hm⟩ := h
  obtain ⟨W,hl',hr',he',hw⟩ := normalize_mode hl hr hv he _ hq'.le
  obtain ⟨ht,X,hp,hx,hx',_,hd⟩ := hc μ W hl' hr' hw he' hm
  refine ⟨ht,X,hp,hx,hx',?_⟩
  rw [← hw] at hd ⊢
  exact energy_polar hf hs he' hm hd

theorem HighPair.transfer (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ * A) - (F A)ᴴ * F A).PosSemidef)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hp : Projection P) (hq : Projection Q)
    (hp' : 0 < P.trace.re) (hq' : 0 < Q.trace.re)
    (hPQ : P.trace.re ≤ Q.trace.re → PolarControl F ρ P Q)
    (hQP : Q.trace.re ≤ P.trace.re → PolarControl F ρ Q P)
    (h : HighPair F ρ P Q) :
    ∃ X : Matrix n n ℂ, P*X=X ∧ X*Q=X ∧ Projection (Xᴴ*X) ∧
      (1-2*ρ) * Q.trace.re ≤ (Xᴴ*X).trace.re ∧
      Cheeger.energy F X ≤ 36*ρ*Q.trace.re := by
  rcases le_total P.trace.re Q.trace.re with hle|hle
  · obtain ⟨ht,X,h₁,h₂,h₃,h₄⟩ := h.polar hf hs hq' (hPQ hle)
    have h0 : Projection ((Xᴴ)ᴴ * Xᴴ) := by rw [conjTranspose_conjTranspose,h₁];exact hp
    refine ⟨X,h₂,h₃,?_,?_,?_⟩
    · simpa only [conjTranspose_conjTranspose] using range_proj h0
    · rw [trace_mul_comm,h₁]
      exact ht
    · linarith only [h₄,mul_pos hρ hq']
  · obtain ⟨ht,X,h₁,h₂,h₃,h₄⟩ := (h.symm hf hp hq).polar hf hs hp' (hQP hle)
    refine ⟨Xᴴ,?_,?_,?_,?_,?_⟩
    · simpa only [conjTranspose_mul,hp.herm] using congrArg conjTranspose h₃
    · simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose h₂
    · rw [conjTranspose_conjTranspose,h₁]
      exact hq
    · rw [conjTranspose_conjTranspose,h₁]
      linarith only [mul_pos hρ hq']
    · rw [energy_star hf]
      have he : P.trace.re ≤ 2*Q.trace.re := by
        linarith only [ht,mul_le_mul_of_nonneg_right hρ' hp'.le]
      linarith only [h₄,mul_le_mul_of_nonneg_left he hρ.le]

end LinearTest.Internal.Improvement
