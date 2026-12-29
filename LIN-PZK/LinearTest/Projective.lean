import LinearTest.BornSchmidt
import LinearTest.Rows
import LinearTest.Dilation
import LinearTest.PVMTransport
import LinearTest.Pure

/-!
# Projective row rounding in the common Schmidt basis
The coefficient matrix is diagonal. The answer measurements are unrestricted
projective measurements. Illegal Alice answers are repaired before rounding.
-/
noncomputable section
namespace LinearTest.Rows
open Matrix Finset Game Measurement BornSchmidt
open scoped Matrix BigOperators

/-- A concrete conclusion of Lemma 3.2. The error controls the ordered
product and **each** pairwise commutator in the row. -/
def Tracial (G : LCS) (ε : ℝ) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), 0 < Fintype.card n ∧
    ∃ (U : Fin G.vars → unitaryGroup n ℂ) (e : Fin G.rows → ℝ),
      (∀ j, U j * U j = 1) ∧
      (∀ r, Residual (fun i => U (G.port r i)) (G.rhs r) (e r)) ∧
      (𝔼 t, e (G.draw t)) ≤ factor G.maxArity * (16 * ε + 8 * Real.sqrt (2 * ε))

variable {m : Type} [Fintype m] [DecidableEq m]

def diag (d : m → ℝ) := diagonal (fun i => (d i : ℂ))

theorem diag_unit {d : m → ℝ} (hn : ∑ i, (d i)^2 = 1) :
    ∑ i, ∑ j, ‖diag d i j‖ ^ 2 = 1 := by
  rw [← mass_entries]
  exact Disagreement.schmidt_state hn

theorem projective (G : LCS) {d : m → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hn : ∑ i, (d i)^2 = 1)
    {P : ∀ r : Fin G.rows, Answer G r → Mat m}
    {Q : Fin G.vars → Bool → Mat m}
    (hp : ∀ r, PVM (P r)) (hq : ∀ j, PVM (Q j)) {ε : ℝ}
    (he : 1 - (𝔼 t, 𝔼 i, win (Pure.state (diag d) (diag_unit hn))
      (asPOVM (hp (G.draw t))) (asPOVM (hq (G.port (G.draw t) i)))
      (accepts (G := G) (G.draw t) i)) ≤ ε) : Tracial G ε := by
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
  obtain ⟨s, hdim, U, e, ht⟩ := rounded_rows G hd hn A Y hA hY hC hS (ε := ε) (by
    refine le_trans ?_ he
    let w := fun (r : Fin G.rows) (i : Fin (G.arity r)) =>
      win (Pure.state (diag d) (diag_unit hn)) (asPOVM (hp r))
        (asPOVM (hq (G.port r i))) (accepts (G := G) r i)
    have h : (𝔼 t, 𝔼 i, (1 - w (G.draw t) i)) = 1 - (𝔼 t, 𝔼 i, w (G.draw t) i) := by
      have hh (t : Tape G) : (𝔼 _ : Fin (G.arity (G.draw t)), (1 : ℝ)) = 1 := by
        haveI : NeZero (G.arity (G.draw t)) := ⟨(G.positive _).ne'⟩
        exact Fintype.expect_const _
      simp only [expect_sub_distrib, hh, Fintype.expect_const]
    apply le_trans _ h.le
    apply expect_le_expect
    intro t _
    apply expect_le_expect
    intro i _
    exact (aux (G.draw t) (G.port (G.draw t) i)).2.2.2.2 i)
  exact ⟨{i // s ≤ (d i)^2}, inferInstance, inferInstance, hdim, U, e, ht⟩

abbrev Enlarged (m Y : Type) := m ⊕ (Y × m)

def first (m Y : Type) : m ↪ Enlarged m Y := ⟨Sum.inl, Sum.inl_injective⟩

/-- Combine the fixed first-summand dilation with an arbitrary common
isometric change of basis. The same isometry works for all questions. -/
theorem transport {X Y W : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype W] [DecidableEq W] (p : POVM m X) (x₀ : X) (f : X ↪ Y)
    (L : Matrix W (Enlarged m Y) ℂ) (hL : Lᴴ * L = 1) :
    let J := L * PVMTransport.incl (first m Y)
    ∃ P : X → Mat W, PVM P ∧ ∀ x, Jᴴ * P x * J = p.effect x := by
  let F := PVMTransport.incl (first m Y)
  obtain ⟨Q, hq, hc⟩ := dilateInto p x₀ f
  obtain ⟨P, hp, he⟩ := PVMTransport.lift hq x₀ L hL
  refine ⟨P, hp, fun x => ?_⟩
  change (L * F)ᴴ * P x * (L * F) = _
  rw [conjTranspose_mul, Matrix.mul_assoc Fᴴ, ← Matrix.mul_assoc,
    Matrix.mul_assoc Fᴴ _ L, he]
  ext i j
  rw [PVMTransport.compression]
  exact hc x i j

end LinearTest.Rows
