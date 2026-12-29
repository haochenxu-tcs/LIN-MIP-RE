import LinearTest.InternalPowers

/-! # Finite bicommutant theorem and orthogonal matrix projection

The coefficients of the orthogonal projection, viewed as maps between
columns, lie in the commutant. This proves bicommutant equality without
a classification of finite-dimensional algebras.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Filter Center Finset
open scoped Matrix Topology InnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n]
  (C : Subalgebra ℂ (Matrix n n ℂ))

def starClosed : Prop := ∀ A ∈ C, Aᴴ ∈ C

def dual : Subalgebra ℂ (Matrix n n ℂ) :=
  Subalgebra.centralizer ℂ (C : Set (Matrix n n ℂ))

theorem dual_closed (hc : starClosed C) : starClosed (dual C) := by
  intro B hb A ha
  have he := congrArg conjTranspose (hb Aᴴ (hc A ha)).symm
  rwa [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose] at he

def matrixSpace : Submodule ℂ (EuclideanSpace ℂ (n × n)) where
  carrier := {x | mat x ∈ C}
  zero_mem' := C.zero_mem
  add_mem' := fun ha hb => C.add_mem ha hb
  smul_mem' a _ ha := C.smul_mem ha a

def matrixExpectation : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := mat ((matrixSpace C).orthogonalProjection (vec A))
  map_add' A B := by
    change mat ((matrixSpace C).orthogonalProjection (vec A + vec B)).val = _
    rw [map_add]
    rfl
  map_smul' z A := by
    change mat ((matrixSpace C).orthogonalProjection (z • vec A)).val = _
    rw [map_smul]
    rfl

theorem expectation_mem (A : Matrix n n ℂ) : matrixExpectation C A ∈ C :=
  ((matrixSpace C).orthogonalProjection (vec A)).property

theorem expectation_self {A : Matrix n n ℂ} (ha : A ∈ C) : matrixExpectation C A = A :=
  congrArg (fun z : matrixSpace C => mat z.val)
    (Submodule.orthogonalProjection_mem_subspace_eq_self (⟨vec A,ha⟩ : matrixSpace C))

omit [DecidableEq n] in
theorem inner_vec (B D : Matrix n n ℂ) :
    ⟪vec B, vec D⟫_ℂ = (Bᴴ * D).trace := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,sum_comm]
  simp only [trace,diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,RCLike.inner_apply,mul_comm]
  rfl

theorem expectation_orthogonal (A B : Matrix n n ℂ) (hb : B ∈ C) :
    ((A - matrixExpectation C A)ᴴ * B).trace = 0 := by
  rw [← inner_vec]
  have he : vec (matrixExpectation C A) =
      ((matrixSpace C).orthogonalProjection (vec A) : EuclideanSpace ℂ (n × n)) := vec_mat _
  change ⟪vec A - vec (matrixExpectation C A),vec B⟫_ℂ = 0
  rw [he]
  exact Submodule.orthogonalProjection_inner_eq_zero _ _ (show vec B ∈ matrixSpace C from hb)

theorem expectation_unique (A B : Matrix n n ℂ) (hb : B ∈ C)
    (ho : ∀ D ∈ C, ((A-B)ᴴ * D).trace = 0) : matrixExpectation C A = B := by
  refine congrArg mat (Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (u:=vec A) (show vec B ∈ matrixSpace C from hb) ?_)
  intro w hw
  change ⟪vec (A-B),w⟫_ℂ = 0
  conv_lhs => rhs; rw [← vec_mat w]
  rw [inner_vec]
  exact ho (mat w) hw

theorem expectation_left (hc : starClosed C) (A B : Matrix n n ℂ) (hb : B ∈ C) :
    matrixExpectation C (B*A) = B * matrixExpectation C A := by
  refine expectation_unique C _ _ (C.mul_mem hb (expectation_mem C A)) ?_
  intro D hd
  rw [← Matrix.mul_sub,conjTranspose_mul,Matrix.mul_assoc]
  exact expectation_orthogonal C _ _ (C.mul_mem (hc _ hb) hd)

theorem expectation_right (hc : starClosed C) (A B : Matrix n n ℂ) (hb : B ∈ C) :
    matrixExpectation C (A*B) = matrixExpectation C A * B := by
  refine expectation_unique C _ _ (C.mul_mem (expectation_mem C A) hb) ?_
  intro D hd
  rw [← Matrix.sub_mul,conjTranspose_mul,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]
  exact expectation_orthogonal C _ _ (C.mul_mem hd (hc _ hb))

private def cell (j k : n) : Matrix n n ℂ := Matrix.of fun a b =>
  if a = j then (if b = k then 1 else 0) else 0

private theorem cell_sum : ∑ j : n, cell j j = 1 := by
  ext a b
  simp [cell,Matrix.sum_apply,Matrix.one_apply,eq_comm]

private theorem mul_cell (A : Matrix n n ℂ) (j k : n) :
    A * cell j k = ∑ i, A i j • cell i k := by
  ext a b
  simp [cell,Matrix.sum_apply,Matrix.mul_apply,eq_comm]

private def column (i k : n) : Matrix n n ℂ :=
  Matrix.of fun a j => matrixExpectation C (cell j k) a i

private theorem column_mul (A : Matrix n n ℂ) (i k a j : n) :
    (column C i k * A) a j = matrixExpectation C (A * cell j k) a i := by
  rw [mul_cell,map_sum,Matrix.sum_apply,Matrix.mul_apply]
  exact sum_congr rfl fun b _ => by rw [map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm];rfl

private theorem column_mem (hc : starClosed C) (i k : n) : column C i k ∈ dual C := by
  intro A ha
  ext a j
  rw [column_mul,expectation_left C hc _ _ ha,Matrix.mul_apply,Matrix.mul_apply]
  rfl

theorem bicommutant (hc : starClosed C) : dual (dual C) = C := by
  apply le_antisymm
  · intro A ha
    have he (k : n) : matrixExpectation C (A * cell k k) =
        A * matrixExpectation C (cell k k) := by
      ext a i
      rw [← column_mul C A i k a k,ha _ (column_mem C hc i k),Matrix.mul_apply,Matrix.mul_apply]
      rfl
    have hh := congrArg (fun f : n → Matrix n n ℂ => ∑ k, f k) (funext he)
    change ∑ k, matrixExpectation C (A * cell k k) = ∑ k, A * matrixExpectation C (cell k k) at hh
    rw [← map_sum,← Matrix.mul_sum,← Matrix.mul_sum,← map_sum,cell_sum,Matrix.mul_one,
      expectation_self C C.one_mem,Matrix.mul_one] at hh
    exact hh ▸ expectation_mem C A
  · exact fun A ha B hb => (hb A ha).symm

end LinearTest.Internal
