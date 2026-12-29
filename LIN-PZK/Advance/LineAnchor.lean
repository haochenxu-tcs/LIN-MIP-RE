import Advance.TransProduct
import Advance.TransAnchor

/-! # Isometries from one minimum-rank representative per component -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}

variable {E : I → Matrix n n ℂ} {t : Finset I} {r : I → I → Prop}
  {o : I → I} {U W : I → Matrix n n ℂ}


structure Anchored (E : I → Matrix n n ℂ) (t : Finset I) (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ρ : ℝ) (r : I → I → Prop) (o : I → I) (U : I → Matrix n n ℂ) : Prop where
  same : ∀ i j, r i j → o i=o j
  initial : ∀ i ∈ t, (U i)ᴴ*U i=E (o i)
  left : ∀ i ∈ t, E i*U i=U i
  right : ∀ i ∈ t, U i*E (o i)=U i
  small : ∀ i ∈ t, Cheeger.energy F (U i) ≤ 36*ρ*(E (o i)).trace.re
  large : ∀ i ∈ t, (1-2*ρ)*(E i).trace.re ≤ (E (o i)).trace.re

theorem high_anchor (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ*A) - (F A)ᴴ*F A).PosSemidef)
    (hr : 0 < ρ) (hr' : ρ ≤ 1/4)
    (hp : Projection P) (hq : Projection Q) (hq' : 0 < Q.trace.re)
    (hc : PolarControl F ρ P Q) (h : HighPair F ρ P Q) :
    ∃ X : Matrix n n ℂ, Xᴴ*X=P ∧ Q*X=X ∧ X*P=X ∧
      Cheeger.energy F X ≤ 36*ρ*P.trace.re ∧ (1-2*ρ)*Q.trace.re ≤ P.trace.re := by
  obtain ⟨ht,Y,hy,hL,hR,he⟩ := h.polar hf hs hq' hc
  refine ⟨Yᴴ,by rw [conjTranspose_conjTranspose,hy],?_,?_,?_,ht⟩
  · simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hR
  · simpa only [conjTranspose_mul,hp.herm] using congrArg conjTranspose hL
  · rw [energy_star hf]
    have hh : Q.trace.re ≤ 2*P.trace.re := by
      linarith only [ht,mul_le_mul_of_nonneg_right hr' hq'.le]
    linarith only [he,mul_le_mul_of_nonneg_left hh hr.le]

theorem choose_isometries (hf : Channel F)
    (hs : ∀ A, (F (Aᴴ*A) - (F A)ᴴ*F A).PosSemidef)
    (hr : 0 < ρ) (hr' : ρ ≤ 1/4)
    (hE : ∀ i, Projection (E i)) (hn : ∀ i, 0 < (E i).trace.re)
    (hc : ∀ i j, (E i).trace.re ≤ (E j).trace.re → PolarControl F ρ (E i) (E j))
    (hre : ∀ i ∈ t, r i i) (hsym : ∀ i j, r i j → r j i)
    (ht : ∀ i j k, r i j → r j k → r i k)
    (hret : ∀ i j, r i j → i ∈ t ∧ j ∈ t)
    (hhi : ∀ i j, r i j → HighPair F ρ (E i) (E j)) :
    ∃ (o : I → I) (U : I → Matrix n n ℂ), Anchored E t F ρ r o U := by
  classical
  obtain ⟨o,ho,hle,heq⟩ := choose_anchor (fun i => (E i).trace.re) hre hsym ht hret
  have hex (i : I) : ∃ A : Matrix n n ℂ, i ∈ t →
      Aᴴ*A=E (o i) ∧ E i*A=A ∧ A*E (o i)=A ∧
      Cheeger.energy F A ≤ 36*ρ*(E (o i)).trace.re ∧
      (1-2*ρ)*(E i).trace.re ≤ (E (o i)).trace.re := by
    by_cases hi : i ∈ t
    · obtain ⟨A,ha⟩ := high_anchor hf hs hr hr' (hE (o i)) (hE i) (hn i)
        (hc _ _ (hle i hi)) (hhi _ _ (ho i hi))
      exact ⟨A,fun _ => ha⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  choose U hu using hex
  exact ⟨o,U,heq,fun i hi => (hu i hi).1,fun i hi => (hu i hi).2.1,
    fun i hi => (hu i hi).2.2.1,fun i hi => (hu i hi).2.2.2.1,
    fun i hi => (hu i hi).2.2.2.2⟩

end LinearTest.Internal.Improvement
