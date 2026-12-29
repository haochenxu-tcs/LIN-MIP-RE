import LinearTest.Unrestricted

/-!
# Arbitrary real row distributions in primary Lemma 3.2

Weights on rows may be zero, irrational, and unrelated to the game tape.
Conditional on any row, the incident variable is still sampled uniformly.
The same error budget controls the row product and every commutator.
-/
noncomputable section
namespace LinearTest.Weighted
open Game Rows Matrix Finset HS Measurement BornSchmidt
open scoped Matrix BigOperators Kronecker

variable {G : LCS}

def weightedScore (S : Strategy G) (ρ : Fin G.rows → ℝ) := ∑ r, ρ r * rowWin S r

theorem bounds (S : Strategy G) (ρ : Fin G.rows → ℝ)
    (hρ : ∀ r, 0 ≤ ρ r) (h1 : ∑ r, ρ r = 1) :
    0 ≤ weightedScore S ρ ∧ weightedScore S ρ ≤ 1 := by
  constructor
  · exact sum_nonneg fun r _ => mul_nonneg (hρ r)
      (expect_nonneg fun _ _ => (win_bounds _ _ _ _).1)
  · apply le_trans _ h1.le
    apply sum_le_sum
    intro r _
    haveI : NeZero (G.arity r) := ⟨(G.positive r).ne'⟩
    apply mul_le_of_le_one_right (hρ r)
    exact expect_le univ_nonempty fun _ _ => (win_bounds _ _ _ _).2

def objective (S : Strategy G) (ρ : Fin G.rows → ℝ) :
    Matrix (Fin S.aliceDim × Fin S.bobDim) (Fin S.aliceDim × Fin S.bobDim) ℂ →ₗ[ℝ] ℝ where
  toFun R := ∑ r, ρ r * 𝔼 i : Fin (G.arity r),
    ∑ a : Answer G r, ∑ b : Bool,
      (if accepts (G := G) r i a b then (1 : ℝ) else 0) *
      (R * ((S.alice r).effect a ⊗ₖ (S.bob (G.port r i)).effect b)).trace.re
  map_add' R Q := by
    simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re, mul_add,
      Finset.sum_add_distrib, Finset.expect_add_distrib]
  map_smul' c R := by
    simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
      RingHom.id_apply, Finset.mul_expect, Finset.mul_sum, mul_left_comm c]

theorem objective_state (S : Strategy G) (ρ : Fin G.rows → ℝ)
    (σ : State (Fin S.aliceDim × Fin S.bobDim)) :
    objective S ρ σ.density = ∑ r, ρ r * 𝔼 i, win σ (S.alice r) (S.bob (G.port r i))
      (accepts (G := G) r i) := by
  simp only [objective, LinearMap.coe_mk, AddHom.coe_mk, win, Game.born, ite_mul, one_mul, zero_mul]

theorem optimize (S : Strategy G) (ρ : Fin G.rows → ℝ) :
    ∃ (D : Matrix (Fin S.aliceDim) (Fin S.bobDim) ℂ) (hn : ∑ i, ∑ j, ‖D i j‖ ^ 2 = 1),
      weightedScore S ρ ≤ ∑ r, ρ r * 𝔼 i, win (Pure.state D hn) (S.alice r)
        (S.bob (G.port r i)) (accepts (G := G) r i) := by
  obtain ⟨D, hn, h⟩ := Pure.best_column S.state (objective S ρ)
  refine ⟨D,hn,?_⟩
  rw [← objective_state]
  rw [objective_state S ρ S.state] at h
  exact h

abbrev Incidence (G : LCS) := Σ r, Fin (G.arity r)

def weight (G : LCS) (ρ : Fin G.rows → ℝ) (p : Incidence G) := ρ p.1 / (G.arity p.1 : ℝ)

theorem incidence (G : LCS) (ρ : Fin G.rows → ℝ) (f : Incidence G → ℝ) :
    ∑ p, weight G ρ p * f p = ∑ r, ρ r * 𝔼 i, f ⟨r,i⟩ := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  unfold weight
  dsimp only
  ring

theorem total (G : LCS) (ρ : Fin G.rows → ℝ) (h1 : ∑ r, ρ r = 1) :
    ∑ p, weight G ρ p = 1 := by
  have h (r : Fin G.rows) : (𝔼 _i : Fin (G.arity r), (1 : ℝ)) = 1 := by
    haveI : NeZero (G.arity r) := ⟨(G.positive _).ne'⟩
    exact Fintype.expect_const _
  simpa only [mul_one, h, h1] using incidence G ρ (fun _ => 1)

variable {m : Type} [Fintype m] [DecidableEq m]

theorem rounded_rows (G : LCS) (ρ : Fin G.rows → ℝ) (hρ : ∀ r, 0 ≤ ρ r) (h1 : ∑ r, ρ r = 1) {d : m → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hn : ∑ i, (d i)^2 = 1)
    (A : ∀ r : Fin G.rows, Fin (G.arity r) → unitaryGroup m ℂ)
    (Y : Fin G.vars → unitaryGroup m ℂ)
    (ha : ∀ r i, A r i * A r i = 1) (hy : ∀ j, Y j * Y j = 1)
    (hc : ∀ r i j, A r i * A r j = A r j * A r i)
    (hs : ∀ r, Measurement.product (fun i => (A r i).val) = Measurement.signed (G.rhs r) 1)
    {ε : ℝ}
    (hε : (∑ r, ρ r * 𝔼 i, Disagreement.loss (diagonal (fun i => (d i : ℂ)))
      (A r i).val (Y (G.port r i)).val) ≤ ε) :
    ∃ s : ℝ, 0 < Fintype.card {i // s ≤ (d i)^2} ∧
      ∃ (U : Fin G.vars → unitaryGroup {i // s ≤ (d i)^2} ℂ) (e : Fin G.rows → ℝ),
        (∀ j, U j * U j = 1) ∧
        (∀ r, Residual (fun i => U (G.port r i)) (G.rhs r) (e r)) ∧
        (∑ r, ρ r * e r) ≤ factor G.maxArity * (16 * ε + 8 * Real.sqrt (2 * ε)) := by
  let X : Incidence G → unitaryGroup m ℂ := fun p => A p.1 p.2
  have hp : ∀ p, 0 ≤ weight G ρ p := fun p => div_nonneg (hρ _) (Nat.cast_nonneg _)
  obtain ⟨s, _, _, hpos, U, hU, hV, hu⟩ :=
    Disagreement.rounded_gap (fun p : Incidence G => G.port p.1 p.2) hd hn (A := X) (Y := Y)
      (fun p => ha _ _) hy hp (total G ρ h1) (ε := ε) (by rw [incidence]; exact hε)
  let V := Rounding.incl (fun i => s ≤ (d i)^2)
  refine ⟨s, hpos, U, fun r => budget (A r) (fun i => U (G.port r i)) V G.maxArity, hU,
    fun r => row_bound _ _ hV _ (G.width r) (hc r) (hs r), ?_⟩
  rw [incidence] at hu
  simp only [budget, mul_left_comm _ (factor G.maxArity), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hu (by unfold factor; positivity)

def WeightedTracial (G : LCS) (ρ : Fin G.rows → ℝ) (ε : ℝ) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), 0 < Fintype.card n ∧
    ∃ (U : Fin G.vars → unitaryGroup n ℂ) (e : Fin G.rows → ℝ),
      (∀ j, U j * U j = 1) ∧
      (∀ r, Residual (fun i => U (G.port r i)) (G.rhs r) (e r)) ∧
      (∑ r, ρ r * e r) ≤ factor G.maxArity * (16 * ε + 8 * Real.sqrt (2 * ε))

theorem projective (G : LCS) (ρ : Fin G.rows → ℝ) (hρ : ∀ r, 0 ≤ ρ r) (h1 : ∑ r, ρ r = 1) {d : m → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hn : ∑ i, (d i)^2 = 1)
    {P : ∀ r : Fin G.rows, Answer G r → Mat m}
    {Q : Fin G.vars → Bool → Mat m}
    (hp : ∀ r, PVM (P r)) (hq : ∀ j, PVM (Q j)) {ε : ℝ}
    (he : 1 - (∑ r, ρ r * 𝔼 i, win (Pure.state (Rows.diag d) (diag_unit hn))
      (asPOVM (hp r)) (asPOVM (hq (G.port r i)))
      (accepts (G := G) r i)) ≤ ε) : WeightedTracial G ρ ε := by
  choose a ha using fun r => legal_exists (G.positive r) (G.rhs r)
  let A := fun r => alice (hp r) (G.rhs r) (a r)
  let Y := fun j => bobUnit (hq j)
  have aux (r : Fin G.rows) (j : Fin G.vars) :=
    row_reflections (hp r) (hq j) (Disagreement.schmidt_state hn) (G.rhs r) (a r) (ha r)
  let r₀ := G.draw (fun _ => false)
  let v₀ := G.port r₀ ⟨0, G.positive r₀⟩
  have hA := fun r => (aux r v₀).1
  have hY := fun j => (aux r₀ j).2.1
  have hC := fun r => (aux r v₀).2.2.1
  have hS := fun r => (aux r v₀).2.2.2.1
  obtain ⟨s, hdim, U, e, ht⟩ := Weighted.rounded_rows G ρ hρ h1 hd hn A Y hA hY hC hS (ε := ε) (by
    refine le_trans ?_ he
    let w := fun (r : Fin G.rows) (i : Fin (G.arity r)) =>
      win (Pure.state (Rows.diag d) (diag_unit hn)) (asPOVM (hp r))
        (asPOVM (hq (G.port r i))) (accepts (G := G) r i)
    have h : (∑ r, ρ r * 𝔼 i, (1 - w r i)) = 1 - (∑ r, ρ r * 𝔼 i, w r i) := by
      have hh (r : Fin G.rows) : (𝔼 _ : Fin (G.arity r), (1 : ℝ)) = 1 := by
        haveI : NeZero (G.arity r) := ⟨(G.positive _).ne'⟩
        exact Fintype.expect_const _
      simp only [expect_sub_distrib, hh, mul_sub, mul_one, sum_sub_distrib, h1]
    apply le_trans _ h.le
    apply sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (hρ r)
    apply expect_le_expect
    intro i _
    exact (aux r (G.port r i)).2.2.2.2 i)
  exact ⟨{i // s ≤ (d i)^2}, inferInstance, inferInstance, hdim, U, e, ht⟩

theorem unrestricted {G : LCS} (S : Strategy G) (ρ : Fin G.rows → ℝ)
    (hρ : ∀ r, 0 ≤ ρ r) (h1 : ∑ r, ρ r = 1) : WeightedTracial G ρ (1 - weightedScore S ρ) := by
  classical
  obtain ⟨D, hn, hscore⟩ := optimize S ρ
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
  have basis : (L * F) * D * (R * H)ᵀ = Rows.diag d := by
    rw [transpose_mul]
    unfold E at hD
    simp only [Matrix.mul_assoc] at hD ⊢
    unfold Rows.diag
    convert hD using 1
    ext i j
    by_cases h : i = j <;> simp [diagonal_apply, h]
  choose P hP cP using fun r =>
    transport (S.alice r) (fun _ => false) (emb r) L hL
  choose Q hQ cQ using fun j =>
    transport (S.bob j) false (Function.Embedding.refl Bool) R hR
  refine Weighted.projective G ρ hρ h1 hd normd hP hQ (sub_le_sub_left (hscore.trans ?_) 1)
  apply sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (hρ r)
  apply expect_le_expect
  intro i _
  exact (BornTransport.win (a := S.alice r)
    (b := S.bob (G.port r i)) (A := asPOVM (hP r))
    (B := asPOVM (hQ (G.port r i))) hn (diag_unit normd) basis
    (cP r) (cQ (G.port r i))
    (accepts (G := G) r i)).le

/-- The explicit O_k(√ε) form. Each row has an error budget that
simultaneously covers its squared product and every squared commutator. -/
theorem lemma_3_2 {G : LCS} (S : Strategy G) (ρ : Fin G.rows → ℝ)
    (hρ : ∀ r, 0 ≤ ρ r) (h1 : ∑ r, ρ r = 1) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), 0 < Fintype.card n ∧
      ∃ (U : Fin G.vars → unitaryGroup n ℂ) (e : Fin G.rows → ℝ),
        (∀ j, U j * U j = 1) ∧
        (∀ r, Residual (fun i => U (G.port r i)) (G.rhs r) (e r)) ∧
        (∑ r, ρ r * e r) ≤ 28 * factor G.maxArity * Real.sqrt (1 - weightedScore S ρ) := by
  obtain ⟨n, fn, dn, hn, U, e, hu, he, hb⟩ := Weighted.unrestricted S ρ hρ h1
  refine ⟨n, fn, dn, hn, U, e, hu, he, hb.trans ?_⟩
  have h := bounds S ρ hρ h1
  have h₀ : 0 ≤ 1 - weightedScore S ρ := by linarith [h.2]
  have hl : 1 - weightedScore S ρ ≤ Real.sqrt (1 - weightedScore S ρ) := by
    nlinarith [Real.sq_sqrt h₀, Real.sqrt_nonneg (1 - weightedScore S ρ), h.1]
  have hh : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm 28, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold factor; positivity)
  linarith only [hl, mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (1 - weightedScore S ρ))]

end LinearTest.Weighted
