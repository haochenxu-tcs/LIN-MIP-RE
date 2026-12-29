import LinearTest.Projective
import LinearTest.CommonBasis
import LinearTest.BornTransport

/-! # Lemma 3.2 for arbitrary finite tensor strategies
Every dimension and every measurement in the input comes from the
strategy. The output is obtained on a single nonzero spectral cut.
-/
noncomputable section
namespace LinearTest.Rows
open Matrix Finset Game
open scoped Matrix BigOperators

/-- Simultaneous Naimark dilation, extension to common Schmidt coordinates,
removal of illegal answers, common threshold, sign rounding and telescoping.
The loss parameter is the actual rejection probability of the strategy. -/
theorem unrestricted {G : LCS} (S : Strategy G) : Tracial G (1 - score S) := by
  classical
  obtain ⟨D, hn, hscore⟩ := Pure.optimize S
  let X := Σ r, Answer G r
  let emb : ∀ r, Answer G r ↪ X := fun r =>
    ⟨fun a => ⟨r, a⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  let f := first (Fin S.aliceDim) X
  let g := first (Fin S.bobDim) Bool
  let F := PVMTransport.incl f
  let H := PVMTransport.incl g
  let E := F * D * Hᵀ
  have hE : Pure.mass E = 1 :=
    (BornTransport.mass (D := D) (E := E) rfl
      (PVMTransport.incl_isometry f) (PVMTransport.incl_isometry g)).symm.trans hn
  obtain ⟨d, L, R, hd, hL, hR, hD, hm⟩ := CommonBasis.into_diagonal E
  have normd : ∑ i, d i ^ 2 = 1 := hm.trans hE
  have basis : (L * F) * D * (R * H)ᵀ = diag d := by
    rw [transpose_mul]
    unfold E at hD
    simp only [Matrix.mul_assoc] at hD ⊢
    unfold diag
    convert hD using 1
    ext i j
    by_cases h : i = j <;> simp [diagonal_apply, h]
  choose P hP cP using fun r =>
    transport (S.alice r) (fun _ => false) (emb r) L hL
  choose Q hQ cQ using fun j =>
    transport (S.bob j) false (Function.Embedding.refl Bool) R hR
  refine projective G hd normd hP hQ (sub_le_sub_left (hscore.trans ?_) 1)
  apply expect_le_expect
  intro t _
  apply expect_le_expect
  intro i _
  exact (BornTransport.win (a := S.alice (G.draw t))
    (b := S.bob (G.port (G.draw t) i)) (A := asPOVM (hP (G.draw t)))
    (B := asPOVM (hQ (G.port (G.draw t) i))) hn (diag_unit normd) basis
    (cP (G.draw t)) (cQ (G.port (G.draw t) i))
    (accepts (G := G) (G.draw t) i)).le

/-- The explicit O_k(√ε) form. Each row has an error budget that
simultaneously covers its squared product and every squared commutator. -/
theorem lemma_3_2 {G : LCS} (S : Strategy G) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), 0 < Fintype.card n ∧
      ∃ (U : Fin G.vars → unitaryGroup n ℂ) (e : Fin G.rows → ℝ),
        (∀ j, U j * U j = 1) ∧
        (∀ r, Residual (fun i => U (G.port r i)) (G.rhs r) (e r)) ∧
        (𝔼 t, e (G.draw t)) ≤ 28 * factor G.maxArity * Real.sqrt (1 - score S) := by
  obtain ⟨n, fn, dn, hn, U, e, hu, he, hb⟩ := unrestricted S
  refine ⟨n, fn, dn, hn, U, e, hu, he, hb.trans ?_⟩
  have h := score_bounds S
  have h₀ : 0 ≤ 1 - score S := by linarith [h.2]
  have hl : 1 - score S ≤ Real.sqrt (1 - score S) := by
    nlinarith [Real.sq_sqrt h₀, Real.sqrt_nonneg (1 - score S), h.1]
  have hh : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm 28, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold factor; positivity)
  linarith only [hl, mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (1 - score S))]

end LinearTest.Rows
