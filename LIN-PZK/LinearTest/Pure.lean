import LinearTest.Game

/-!
# One pure state suffices for fixed POVMs

Primary Lemma 3.2, initial reduction. Decompose the given mixed state using
the columns of its positive semidefinite square root. A single normalized
column attains at least the original score on the entire verifier. Neither
local dimension nor any POVM changes.
-/

noncomputable section
namespace LinearTest.Pure

open Matrix Finset Game
open scoped Matrix Kronecker ComplexOrder BigOperators

variable {A B : Type} [Fintype A] [Fintype B]

def flatten (D : Matrix A B ℂ) : Matrix (A × B) Unit ℂ := fun ij _ => D ij.1 ij.2

def density (D : Matrix A B ℂ) := flatten D * (flatten D)ᴴ

def mass (D : Matrix A B ℂ) : ℝ := ∑ i, ∑ j, ‖D i j‖ ^ 2

theorem density_trace (D : Matrix A B ℂ) :
    (density D).trace = (mass D : ℂ) := by
  rw [density, trace_mul_comm]
  simp only [mass, trace, Fintype.sum_unique, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    conjTranspose_apply, flatten, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def state (D : Matrix A B ℂ) (hn : ∑ i, ∑ j, ‖D i j‖ ^ 2 = 1) : State (A × B) where
  density := density D
  positive := posSemidef_self_mul_conjTranspose _
  trace_one := by rw [density_trace, mass, hn, Complex.ofReal_one]

theorem mass_nonneg (D : Matrix A B ℂ) : 0 ≤ mass D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem density_zero {D : Matrix A B ℂ} (h : mass D = 0) : density D = 0 := by
  have hz : flatten D = 0 := by
    ext ⟨i,j⟩ _
    have hi : ∑ k, ‖D i k‖ ^ 2 ≤ mass D :=
      single_le_sum (f := fun l => ∑ k, ‖D l k‖ ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    have hj : ‖D i j‖ ^ 2 ≤ ∑ k, ‖D i k‖ ^ 2 :=
      single_le_sum (f := fun k => ‖D i k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    have he := le_antisymm (hj.trans (hi.trans h.le)) (sq_nonneg _)
    change D i j = 0
    simpa using he
  rw [density, hz, Matrix.zero_mul]

omit [Fintype A] [Fintype B] in
theorem density_smul (c : ℝ) (D : Matrix A B ℂ) :
    density (c • D) = c^2 • density D := by
  have h : flatten (c • D) = c • flatten D := rfl
  rw [density, h, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq, density]

/-- Normalization of a nonzero column with its exact convex weight. -/
theorem normalize (D : Matrix A B ℂ) (h : 0 < mass D) :
    ∃ U : Matrix A B ℂ, mass U = 1 ∧ density D = mass D • density U := by
  let c := (Real.sqrt (mass D))⁻¹
  have hc : mass D * c^2 = 1 := by
    unfold c
    rw [inv_pow, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']
  have hu : density D = mass D • density (c • D) := by
    rw [density_smul, smul_smul, hc, one_smul]
  refine ⟨c • D, ?_, hu⟩
  have he := congrArg (fun R => (Matrix.trace R).re) hu
  simp only [Matrix.trace_smul, density_trace, Complex.smul_re, Complex.ofReal_re, smul_eq_mul] at he
  exact mul_left_cancel₀ h.ne' (he.symm.trans (mul_one _).symm)

variable {G : LCS}

/-- Evaluate all verifier frequencies against an arbitrary density input.
This linear extension also acts on unnormalized columns. -/
def objective (S : Strategy G) :
    Matrix (Fin S.aliceDim × Fin S.bobDim) (Fin S.aliceDim × Fin S.bobDim) ℂ →ₗ[ℝ] ℝ where
  toFun R := 𝔼 t, 𝔼 i : Fin (G.arity (G.draw t)),
    ∑ a : Answer G (G.draw t), ∑ b : Bool,
      (if accepts (G := G) (G.draw t) i a b then (1 : ℝ) else 0) *
      (R * ((S.alice (G.draw t)).effect a ⊗ₖ (S.bob (G.port (G.draw t) i)).effect b)).trace.re
  map_add' R Q := by
    simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re, mul_add,
      Finset.sum_add_distrib, Finset.expect_add_distrib]
  map_smul' c R := by
    simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
      RingHom.id_apply, Finset.mul_expect, Finset.mul_sum, mul_left_comm c]

theorem objective_state (S : Strategy G) (ρ : State (Fin S.aliceDim × Fin S.bobDim)) :
    objective S ρ.density = 𝔼 t, 𝔼 i, win ρ (S.alice (G.draw t)) (S.bob (G.port (G.draw t) i))
      (accepts (G := G) (G.draw t) i) := by
  simp only [objective, LinearMap.coe_mk, AddHom.coe_mk, win, born, ite_mul, one_mul, zero_mul]

/-- Reshape one square-root column in the original tensor coordinates. -/
def column [DecidableEq A] [DecidableEq B] (ρ : State (A × B)) (k : A × B) :
    Matrix A B ℂ := fun a b => ρ.positive.sqrt (a,b) k

theorem decompose [DecidableEq A] [DecidableEq B] (ρ : State (A × B)) :
    ∑ k, density (column ρ k) = ρ.density := by
  calc
    _ = ρ.positive.sqrt * ρ.positive.sqrtᴴ := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp only [Matrix.sum_apply, density, Matrix.mul_apply, Fintype.sum_unique,
        conjTranspose_apply, flatten, column]
    _ = _ := by rw [ρ.positive.posSemidef_sqrt.1.eq, ρ.positive.sqrt_mul_self]

/-- A finite barycenter cannot score strictly above every positive-weight
normalized column. Zero-weight columns contribute exactly zero. -/
theorem best_column [DecidableEq A] [DecidableEq B] (ρ : State (A × B))
    (L : Matrix (A × B) (A × B) ℂ →ₗ[ℝ] ℝ) :
    ∃ U : Matrix A B ℂ, mass U = 1 ∧ L ρ.density ≤ L (density U) := by
  classical
  have hsum : ∑ k, mass (column ρ k) = 1 := by
    have he := congrArg (fun R => (Matrix.trace R).re) (decompose ρ)
    simpa only [Matrix.trace_sum, Complex.re_sum, density_trace, Complex.ofReal_re,
      ρ.trace_one, Complex.one_re] using he
  have hsome : ∃ k, 0 < mass (column ρ k) := by
    by_contra! h
    have hb := sum_nonpos (s := univ) (fun k _ => h k)
    rw [hsum] at hb
    exact not_le_of_gt zero_lt_one hb
  by_contra! hbad
  have hlt (k : A × B) (hk : 0 < mass (column ρ k)) :
      L (density (column ρ k)) < mass (column ρ k) * L ρ.density := by
    obtain ⟨U,hu,he⟩ := normalize (column ρ k) hk
    rw [he, map_smul, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hbad U hu) hk
  obtain ⟨k,hk⟩ := hsome
  have hb : ∑ j, L (density (column ρ j)) < ∑ j, mass (column ρ j) * L ρ.density := by
    refine Finset.sum_lt_sum ?_ ⟨k,mem_univ _,hlt k hk⟩
    intro j _
    rcases (mass_nonneg (column ρ j)).eq_or_lt with hj | hj
    · rw [density_zero hj.symm, map_zero, ← hj, zero_mul]
    · exact (hlt j hj).le
  rw [← map_sum, decompose, ← sum_mul, hsum, one_mul] at hb
  exact (lt_irrefl _ hb)

/-- One pure vector for the entire verifier, preserving both POVM families. -/
theorem optimize (S : Strategy G) :
    ∃ (D : Matrix (Fin S.aliceDim) (Fin S.bobDim) ℂ) (hn : ∑ i, ∑ j, ‖D i j‖ ^ 2 = 1),
      score S ≤ 𝔼 t, 𝔼 i, win (state D hn) (S.alice (G.draw t)) (S.bob (G.port (G.draw t) i))
        (accepts (G := G) (G.draw t) i) := by
  obtain ⟨D, hn, h⟩ := best_column S.state (objective S)
  refine ⟨D,hn,?_⟩
  rw [← objective_state]
  rw [objective_state S S.state] at h
  exact h

end LinearTest.Pure
