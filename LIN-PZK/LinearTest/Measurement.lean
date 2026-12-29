import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Module

/-!
# From an operator solution to perfect quantum play (Proposition 3.1)

Matrices act on complex column vectors. A bipartite vector is its coefficient
matrix, so the action of A on the left and B on the right is A Ψ Bᵀ.
The bit false has eigenvalue +1 and the bit true has eigenvalue −1.
-/

namespace LinearTest.Measurement
open Matrix
noncomputable section

abbrev Mat (n : Type*) := Matrix n n ℂ

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

structure Reflection (X : Mat n) : Prop where
  herm : Xᴴ = X
  sq : X * X = 1

structure PVM {α : Type*} [Fintype α] (P : α → Mat n) : Prop where
  herm : ∀ a, (P a)ᴴ = P a
  idem : ∀ a, P a * P a = P a
  orth : ∀ a b, a ≠ b → P a * P b = 0
  total : ∑ a, P a = 1

def signed (b : Bool) (X : Mat n) : Mat n := if b then -X else X

def proj (X : Mat n) (b : Bool) : Mat n := (2 : ℂ)⁻¹ • (1 + signed b X)

theorem proj_herm {X : Mat n} (h : Reflection X) (b : Bool) :
    (proj X b)ᴴ = proj X b := by
  cases b <;> simp [proj, signed, h.herm]

theorem proj_mul {X : Mat n} (h : Reflection X) (b c : Bool) :
    proj X b * proj X c = if b = c then proj X b else 0 := by
  cases b <;> cases c <;>
    simp [proj, signed, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, h.sq] <;> module

omit [Fintype n] in
theorem proj_total (X : Mat n) : ∑ b, proj X b = 1 := by
  simp [Fintype.sum_bool, proj, signed]
  module

theorem proj_pvm {X : Mat n} (h : Reflection X) : PVM (proj X) := by
  refine ⟨proj_herm h, ?_, ?_, proj_total X⟩
  · intro a; rw [proj_mul h, if_pos rfl]
  · intro a b hab; rw [proj_mul h, if_neg hab]

theorem proj_eigen {X : Mat n} (h : Reflection X) (b : Bool) :
    proj X b * X = signed b (proj X b) := by
  cases b <;> simp [proj, signed, Matrix.smul_mul, add_mul, h.sq]
  module

theorem proj_comm {X Y : Mat n} (h : X * Y = Y * X) (b : Bool) :
    proj X b * Y = Y * proj X b := by
  cases b <;> simp [proj, signed, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, h]

/-- Alice's joint spectral projectors, in row order. -/
def joint : {k : ℕ} → (Fin k → Mat n) → (Fin k → Bool) → Mat n
  | 0, _, _ => 1
  | _+1, R, b => proj (R 0) (b 0) * joint (fun i => R i.succ) (fun i => b i.succ)

def product : {k : ℕ} → (Fin k → Mat n) → Mat n
  | 0, _ => 1
  | _+1, R => R 0 * product (fun i => R i.succ)

def parity : {k : ℕ} → (Fin k → Bool) → Bool
  | 0, _ => false
  | _+1, b => b 0 ^^ parity (fun i => b i.succ)

structure RowFamily (R : Fin k → Mat n) : Prop where
  refl : ∀ i, Reflection (R i)
  comm : ∀ i j, R i * R j = R j * R i

theorem RowFamily.tail {R : Fin (k+1) → Mat n} (h : RowFamily R) :
    RowFamily (fun i => R i.succ) :=
  ⟨fun i => h.refl i.succ, fun i j => h.comm i.succ j.succ⟩

theorem joint_total (R : Fin k → Mat n) : ∑ b, joint R b = 1 := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bool)) (joint R),
      Fintype.sum_prod_type]
    change (∑ b : Bool, ∑ t : Fin k → Bool, joint R (Fin.cons b t)) = 1
    simp only [joint, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih, mul_one]
    exact proj_total _

theorem joint_comm {R : Fin k → Mat n} {Y : Mat n} (h : ∀ i, R i * Y = Y * R i)
    (b : Fin k → Bool) : joint R b * Y = Y * joint R b := by
  induction k with
  | zero => simp [joint]
  | succ k ih =>
    rw [joint, mul_assoc, ih (fun i => h i.succ), ← mul_assoc, proj_comm (h 0), mul_assoc]

private theorem commute_head {R : Fin (k+1) → Mat n} (h : RowFamily R)
    (b : Fin k → Bool) (c : Bool) :
    joint (fun i => R i.succ) b * proj (R 0) c =
      proj (R 0) c * joint (fun i => R i.succ) b :=
  joint_comm (fun i => (proj_comm (h.comm 0 i.succ) c).symm) b

theorem joint_herm {R : Fin k → Mat n} (h : RowFamily R) (b : Fin k → Bool) :
    (joint R b)ᴴ = joint R b := by
  induction k with
  | zero => simp [joint]
  | succ k ih =>
    rw [joint, conjTranspose_mul, ih h.tail, proj_herm (h.refl 0), commute_head h]

theorem joint_mul {R : Fin k → Mat n} (h : RowFamily R) (b c : Fin k → Bool) :
    joint R b * joint R c = if b = c then joint R b else 0 := by
  induction k with
  | zero =>
    rw [if_pos (Subsingleton.elim b c), joint, joint, mul_one]
  | succ k ih =>
    rw [joint, joint, mul_assoc, ← mul_assoc (joint _ _), commute_head h,
      mul_assoc (proj (R 0) (c 0)), ← mul_assoc, proj_mul (h.refl 0), ih h.tail]
    have he : b = c ↔ b 0 = c 0 ∧ (fun i : Fin k => b i.succ) = (fun i => c i.succ) := by
      constructor
      · intro hbc; subst c; exact ⟨rfl,rfl⟩
      · rintro ⟨h₀, ht⟩
        funext i
        exact Fin.cases h₀ (fun j => congrFun ht j) i
    simp only [he]
    split_ifs <;> simp_all

theorem joint_pvm {R : Fin k → Mat n} (h : RowFamily R) : PVM (joint R) := by
  refine ⟨joint_herm h, ?_, ?_, joint_total R⟩
  · intro a; rw [joint_mul h, if_pos rfl]
  · intro a b hab; rw [joint_mul h, if_neg hab]

theorem joint_eigen {R : Fin k → Mat n} (h : RowFamily R)
    (b : Fin k → Bool) (i : Fin k) :
    joint R b * R i = signed (b i) (joint R b) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [joint, mul_assoc, joint_comm (fun j => h.comm j.succ 0), ← mul_assoc,
        proj_eigen (h.refl 0)]
      cases h₀ : b 0 <;> simp [signed]
    · rw [joint, mul_assoc, ih h.tail]
      cases h₀ : b j.succ <;> simp [signed, h₀]

theorem response {R : Fin k → Mat n} (h : RowFamily R)
    (b : Fin k → Bool) (i : Fin k) (s : Bool) :
    joint R b * proj (R i) s = if b i = s then joint R b else 0 := by
  cases s <;> cases hb : b i <;>
    simp [proj, Matrix.mul_smul, mul_add, joint_eigen h, signed, hb] <;> module

private theorem product_action {R : Fin k → Mat n} {M : Mat n} (b : Fin k → Bool)
    (h : ∀ i, M * R i = signed (b i) M) : M * product R = signed (parity b) M := by
  induction k with
  | zero => simp [product, parity, signed]
  | succ k ih =>
    have ht := ih (fun i => b i.succ) (fun i => h i.succ)
    rw [product, ← mul_assoc, h 0, parity]
    cases h₀ : b 0 <;> cases ht' : parity (fun i : Fin k => b i.succ) <;>
      simp [signed, ht, ht']

/-- No incorrect row parity has a nonzero joint eigenspace. -/
theorem parity_zero {R : Fin k → Mat n} (h : RowFamily R) {p : Bool}
    (hp : product R = signed p 1) (b : Fin k → Bool) (hb : parity b ≠ p) :
    joint R b = 0 := by
  have he := product_action b (joint_eigen h b)
  rw [hp] at he
  have hn : -(joint R b) = joint R b := by
    cases p <;> cases ht : parity b <;> simp [ht, signed] at he hb
    · exact he.symm
    · exact he
  ext i j
  exact (neg_eq_self ℂ ℂ).mp (congrArg (fun A : Mat n => A i j) hn)

/-- Bob uses the same binary measurement wherever this variable occurs. -/
def bob (X : Mat n) (s : Bool) : Mat n := (proj X s)ᵀ

theorem bob_pvm {X : Mat n} (h : Reflection X) : PVM (bob X) := by
  have hp := proj_pvm h
  constructor
  · intro b
    change ((proj X b)ᵀ)ᴴ = (proj X b)ᵀ
    exact congrArg Matrix.transpose (hp.herm b)
  · intro b
    rw [bob, ← transpose_mul, hp.idem]
  · intro b c hbc
    rw [bob, bob, ← transpose_mul, hp.orth c b hbc.symm, transpose_zero]
  · unfold bob
    rw [← Matrix.transpose_sum, hp.total, transpose_one]

/-- Squared norm of a bipartite vector, expressed by its coefficient matrix. -/
def mass (U : Mat n) : ℝ := (Matrix.trace (Uᴴ * U)).re

omit [DecidableEq n] in
theorem mass_entries (U : Mat n) : mass U = ∑ i, ∑ j, ‖U i j‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp only [mass, trace, diag_apply, Matrix.mul_apply, Complex.re_sum, conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The maximally entangled pure state in the chosen pair of bases. -/
def state (d : Type*) [Fintype d] [DecidableEq d] : Mat d :=
  ((Real.sqrt (Fintype.card d : ℝ))⁻¹ : ℝ) • (1 : Mat d)

/-- Born probability of the pair of projectors A and B on this state. -/
def born (A B : Mat n) : ℝ := mass (A * state n * Bᵀ)

theorem mass_state_mul (A : Mat n) :
    mass (A * state n) = mass A / Fintype.card n := by
  rw [state, Matrix.mul_smul, Matrix.mul_one, mass, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [star_trivial, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mass]
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv, mul_comm]

variable [Nonempty n]

theorem state_normalized : mass (state n) = 1 := by
  have h := mass_state_mul (1 : Mat n)
  rw [Matrix.one_mul] at h
  rw [h]
  simp only [mass, conjTranspose_one, Matrix.one_mul, trace_one, Complex.natCast_re]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

theorem pvm_mass {α : Type*} [Fintype α] {P : α → Mat n} (hp : PVM P) :
    ∑ a, mass (P a * state n) = 1 := by
  simp only [mass_state_mul]
  simp only [mass, hp.herm, hp.idem, ← Finset.sum_div,
    ← Complex.re_sum, ← Matrix.trace_sum, hp.total, trace_one, Complex.natCast_re]
  exact div_self (show (Fintype.card n : ℝ) ≠ 0 by exact_mod_cast (Fintype.card_ne_zero (α := n)))

/-- Acceptance for a prescribed parity and a fixed incident variable. -/
def score (A : (Fin k → Bool) → Mat n) (B : Bool → Mat n) (p : Bool) (i : Fin k) : ℝ :=
  ∑ b, ∑ s, if parity b = p ∧ b i = s then born (A b) (B s) else 0

theorem perfect_score {R : Fin k → Mat n} (h : RowFamily R) {p : Bool}
    (hp : product R = signed p 1) (i : Fin k) :
    score (joint R) (bob (R i)) p i = 1 := by
  unfold score
  refine Eq.trans ?_ (pvm_mass (joint_pvm h))
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single (b i)]
  · by_cases hb : parity b = p
    · rw [if_pos ⟨hb, rfl⟩, born, bob, transpose_transpose, state, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, response h, if_pos rfl]
    · rw [if_neg (fun h' => hb h'.1), parity_zero h hp b hb, zero_mul]
      simp [mass]
  · intro s _ hs
    exact if_neg (fun h' => hs h'.2.symm)
  · intro hs
    exact (hs (Finset.mem_univ _)).elim

/-- Exact single-row strategy for every finite nonzero complex dimension
and every arity. In particular the conclusion is simultaneous in all incidences. -/
theorem perfect {R : Fin k → Mat n} (h : RowFamily R) {p : Bool}
    (hp : product R = signed p 1) :
    mass (state n) = 1 ∧ PVM (joint R) ∧
    ∀ i, PVM (bob (R i)) ∧ score (joint R) (bob (R i)) p i = 1 :=
  ⟨state_normalized, joint_pvm h, fun i => ⟨bob_pvm (h.refl i), perfect_score h hp i⟩⟩

end
end LinearTest.Measurement
