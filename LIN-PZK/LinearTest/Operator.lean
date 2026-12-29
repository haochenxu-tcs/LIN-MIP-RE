import LinearTest.Game
import LinearTest.Measurement

/-!
# Operator solutions give attained value one

This connects the joint measurement in coefficient coordinates to the
actual mixed-state and tensor-product convention of `Game.Strategy`.
-/

noncomputable section
namespace LinearTest.Game
open Matrix Finset
open scoped Kronecker ComplexOrder BigOperators

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y]

def asPOVM {P : X → Matrix D D ℂ} (h : Measurement.PVM P) : POVM D X where
  effect := P
  positive x := by
    have hp := posSemidef_conjTranspose_mul_self (P x)
    rw [h.herm, h.idem] at hp
    exact hp
  complete := h.total

def flatten (U : Matrix D D ℂ) : Matrix (D × D) Unit ℂ := fun ij _ => U ij.1 ij.2

omit [DecidableEq D] in
theorem flatten_action (A B U : Matrix D D ℂ) :
    (A ⊗ₖ B) * flatten U = flatten (A * U * Bᵀ) := by
  ext ⟨i,j⟩ t
  simp only [flatten, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [DecidableEq D] in
theorem flatten_trace (U : Matrix D D ℂ) :
    ((flatten U)ᴴ * flatten U).trace = (Measurement.mass U : ℂ) := by
  rw [Measurement.mass_entries]
  simp only [trace, Fintype.sum_unique, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    conjTranspose_apply, flatten, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Pure Bell state as a rank-one density matrix. -/
def bell (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] : State (E × E) where
  density := flatten (Measurement.state E) * (flatten (Measurement.state E))ᴴ
  positive := by
    have h := posSemidef_conjTranspose_mul_self ((flatten (Measurement.state E))ᴴ)
    rw [conjTranspose_conjTranspose] at h
    exact h
  trace_one := by
    rw [trace_mul_comm, flatten_trace, Measurement.state_normalized, Complex.ofReal_one]

variable [Nonempty D]

/-- Equality of the density-matrix Born formula and the coefficient-matrix
squared norm formula, for arbitrary local projective measurements. -/
theorem bell_born {A : X → Matrix D D ℂ} {B : Y → Matrix D D ℂ}
    (ha : Measurement.PVM A) (hb : Measurement.PVM B) (x : X) (y : Y) :
    born (bell D) (asPOVM ha) (asPOVM hb) x y = Measurement.born (A x) (B y) := by
  let C := flatten (Measurement.state D)
  let T := A x ⊗ₖ B y
  have hT : Tᴴ * T = T := by
    have he : Tᴴ = (A x)ᴴ ⊗ₖ (B y)ᴴ := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp [T, kronecker_apply, mul_comm]
    rw [he, ha.herm, hb.herm]
    unfold T
    rw [← mul_kronecker_mul, ha.idem, hb.idem]
  have he : (C * Cᴴ * T).trace = ((T * C)ᴴ * (T * C)).trace := by
    rw [conjTranspose_mul, Matrix.mul_assoc C Cᴴ, trace_mul_comm C,
      Matrix.mul_assoc Cᴴ Tᴴ, ← Matrix.mul_assoc Tᴴ T, hT, Matrix.mul_assoc]
  change (C * Cᴴ * T).trace.re = _
  rw [he]
  unfold T C
  rw [flatten_action, flatten_trace, Complex.ofReal_re]
  rfl

theorem parity_eq {k : ℕ} (b : Fin k → Bool) : parity b = Measurement.parity b := by
  induction k with
  | zero => simp [parity, Measurement.parity]
  | succ k ih =>
    rw [Measurement.parity, ← ih, parity, parity, Fin.sum_univ_succ]
    cases hb : b 0 <;> simp
    have he (m : ℕ) : ((1 + m) % 2 = 1) ↔ ¬ (m % 2 = 1) := by omega
    simp only [he, decide_not]

variable {G : LCS} {d : ℕ}

/-- The same matrix for every occurrence of a given variable. The row product
uses the verifier's ordering, and its sign is the verifier's right hand side. -/
structure OperatorSolution (G : LCS) (d : ℕ) where
  R : Fin G.vars → Matrix (Fin d) (Fin d) ℂ
  refl : ∀ j, Measurement.Reflection (R j)
  comm : ∀ r i j, R (G.port r i) * R (G.port r j) = R (G.port r j) * R (G.port r i)
  prod : ∀ r, Measurement.product (fun i => R (G.port r i)) = Measurement.signed (G.rhs r) 1

variable (S : OperatorSolution G d)

theorem OperatorSolution.family (r : Fin G.rows) :
    Measurement.RowFamily (fun i => S.R (G.port r i)) :=
  ⟨fun i => S.refl (G.port r i), S.comm r⟩

variable [NeZero d]

def operatorStrategy : Strategy G where
  aliceDim := d
  bobDim := d
  alicePos := Nat.pos_of_ne_zero (NeZero.ne d)
  bobPos := Nat.pos_of_ne_zero (NeZero.ne d)
  state := bell (Fin d)
  alice r := asPOVM (Measurement.joint_pvm (S.family r))
  bob j := asPOVM (Measurement.bob_pvm (S.refl j))

theorem operator_incidence (r : Fin G.rows) (i : Fin (G.arity r)) :
    win (operatorStrategy S).state ((operatorStrategy S).alice r)
      ((operatorStrategy S).bob (G.port r i)) (accepts (G := G) r i) = 1 := by
  refine Eq.trans ?_ (Measurement.perfect_score (S.family r) (S.prod r) i)
  unfold win Measurement.score
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hb := bell_born (Measurement.joint_pvm (S.family r))
    (Measurement.bob_pvm (S.refl (G.port r i))) a b
  change (if accepts (G := G) r i a b then
    born (bell (Fin d)) (asPOVM (Measurement.joint_pvm (S.family r)))
      (asPOVM (Measurement.bob_pvm (S.refl (G.port r i)))) a b else 0) = _
  rw [hb]
  simp [accepts, parity_eq]

theorem operator_score : score (operatorStrategy S) = 1 := by
  have h (r : Fin G.rows) : rowWin (operatorStrategy S) r = 1 := by
    haveI : NeZero (G.arity r) := ⟨(G.positive _).ne'⟩
    unfold rowWin
    simp only [operator_incidence, Fintype.expect_const]
  unfold score
  simp only [h, Fintype.expect_const]

include S in
theorem operator_attained : attained G := ⟨operatorStrategy S, operator_score S⟩

end LinearTest.Game
