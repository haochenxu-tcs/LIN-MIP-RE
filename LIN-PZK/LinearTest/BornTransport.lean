import LinearTest.Pure

/-!
# Local transport of pure-state outcome probabilities

Both local dimensions may change. Normalization is given separately on the two
coefficient matrices and no additional properties of the local maps are
needed. This covers the compression part of the dilation and Schmidt steps.
-/

noncomputable section
namespace LinearTest.BornTransport

open Matrix Game
open scoped Matrix Kronecker

variable {m n M N : Type} [Fintype m] [Fintype n]

/-- The action on a rectangular coefficient matrix uses an ordinary
transpose on the right, because both factors act on ket indices. -/
theorem flatten_action (U : Matrix M m ℂ) (V : Matrix N n ℂ) (D : Matrix m n ℂ) :
    (U ⊗ₖ V) * Pure.flatten D = Pure.flatten (U * D * Vᵀ) := by
  ext ⟨i,j⟩ t
  simp only [Pure.flatten, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [Fintype m] [Fintype n] in
theorem tensor_adjoint (U : Matrix M m ℂ) (V : Matrix N n ℂ) :
    (U ⊗ₖ V)ᴴ = Uᴴ ⊗ₖ Vᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [kronecker_apply, mul_comm]

variable [Fintype M] [Fintype N]

omit [Fintype m] [Fintype n] in
theorem tensor_compression (U : Matrix M m ℂ) (V : Matrix N n ℂ)
    (A : Matrix M M ℂ) (B : Matrix N N ℂ) :
    (Uᴴ * A * U) ⊗ₖ (Vᴴ * B * V) = (U ⊗ₖ V)ᴴ * (A ⊗ₖ B) * (U ⊗ₖ V) := by
  rw [tensor_adjoint, mul_kronecker_mul, mul_kronecker_mul]

theorem trace_transport {D : Matrix m n ℂ} {E : Matrix M N ℂ}
    {U : Matrix M m ℂ} {V : Matrix N n ℂ}
    {a : Matrix m m ℂ} {b : Matrix n n ℂ} {A : Matrix M M ℂ} {B : Matrix N N ℂ}
    (hD : U * D * Vᵀ = E) (ha : Uᴴ * A * U = a) (hb : Vᴴ * B * V = b) :
    (Pure.flatten D * (Pure.flatten D)ᴴ * (a ⊗ₖ b)).trace =
    (Pure.flatten E * (Pure.flatten E)ᴴ * (A ⊗ₖ B)).trace := by
  rw [← hD, ← flatten_action, ← ha, ← hb, tensor_compression, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (U ⊗ₖ V)]
  simp only [Matrix.mul_assoc]

variable [DecidableEq m] [DecidableEq n] [DecidableEq M] [DecidableEq N]
  {X Y : Type} [Fintype X] [Fintype Y]
  {D : Matrix m n ℂ} {E : Matrix M N ℂ} {U : Matrix M m ℂ} {V : Matrix N n ℂ}
  {a : POVM m X} {b : POVM n Y} {A : POVM M X} {B : POVM N Y}

/-- Isometries preserve the Frobenius mass of the embedded coefficient matrix. -/
theorem mass (hD : U * D * Vᵀ = E) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    Pure.mass D = Pure.mass E := by
  have he := trace_transport (A := 1) (B := 1) (a := 1) (b := 1) hD
    (by rw [Matrix.mul_one, hU]) (by rw [Matrix.mul_one, hV])
  rw [one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at he
  change (Pure.density D).trace = (Pure.density E).trace at he
  rw [Pure.density_trace, Pure.density_trace] at he
  exact Complex.ofReal_injective he

/-- Equality for each pair of outcomes, in the actual density-matrix model. -/
theorem born (hd : ∑ i, ∑ j, ‖D i j‖^2 = 1) (he : ∑ i, ∑ j, ‖E i j‖^2 = 1)
    (hD : U * D * Vᵀ = E) (ha : ∀ x, Uᴴ * A.effect x * U = a.effect x)
    (hb : ∀ y, Vᴴ * B.effect y * V = b.effect y) (x : X) (y : Y) :
    Game.born (Pure.state D hd) a b x y = Game.born (Pure.state E he) A B x y :=
  congrArg Complex.re (trace_transport hD (ha x) (hb y))

/-- In particular any Boolean acceptance predicate has the same score. -/
theorem win (hd : ∑ i, ∑ j, ‖D i j‖^2 = 1) (he : ∑ i, ∑ j, ‖E i j‖^2 = 1)
    (hD : U * D * Vᵀ = E) (ha : ∀ x, Uᴴ * A.effect x * U = a.effect x)
    (hb : ∀ y, Vᴴ * B.effect y * V = b.effect y) (p : X → Y → Bool) :
    Game.win (Pure.state D hd) a b p = Game.win (Pure.state E he) A B p := by
  simp only [Game.win, born hd he hD ha hb]

end LinearTest.BornTransport
