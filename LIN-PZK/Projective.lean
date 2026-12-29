import Operators
import LinearTest.Unrestricted
import Mathlib.Data.List.FinRange

/-!
# From an arbitrary tensor-product strategy to the incidence estimate (204)

Use the dilation and common basis of the reference formalization. We stop
before its tracial rounding step so the squared error remains linear in the
rejection probability. In coefficient-matrix coordinates Alice acts on the
left and Bob acts on the right by the transpose of his physical observable.
-/
noncomputable section
namespace PZK.Projective

open LinearTest LinearTest.Game Finset Matrix PZK.Operators
open scoped Matrix BigOperators

structure ReflectionStrategy (G : LCS) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ψ : E
  A : ∀ r, Fin (G.arity r) → Op E
  B : Fin G.vars → Op E
  loss : Fin G.rows → ℝ
  normalized : ‖ψ‖ = 1
  aInv : ∀ r i v, A r i (A r i v) = v
  bInv : ∀ j v, B j (B j v) = v
  aContract : ∀ r i, Contraction (A r i)
  bContract : ∀ j, Contraction (B j)
  cross : ∀ j r i v, B j (A r i v) = A r i (B j v)
  rowComm : ∀ r i j v, A r i (A r j v) = A r j (A r i v)
  parity : ∀ r v, ((List.finRange (G.arity r)).reverse.map (A r)).prod v =
    (if G.rhs r then (-1 : ℝ) else 1) • v
  nonneg : ∀ r, 0 ≤ loss r
  estimate : ∀ r i, ‖B (G.port r i) ψ - A r i ψ‖ ≤ 4 * Real.sqrt (loss r)

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {G : LCS} {m : Type} [Fintype m] [DecidableEq m]

def left (U : Matrix m m ℂ) : Op (Matrix m m ℂ) where
  toFun v := U * v
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def right (U : Matrix m m ℂ) : Op (Matrix m m ℂ) where
  toFun v := v * U
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

omit [DecidableEq m] in
@[simp] theorem left_apply (U v : Matrix m m ℂ) : left U v = U * v := rfl
omit [DecidableEq m] in
@[simp] theorem right_apply (U v : Matrix m m ℂ) : right U v = v * U := rfl

/-- The local unitaries and the pure coefficient matrix are retained so that
sequential measurement effects can be constructed on the two original sides
of this enlarged tensor product. -/
structure MatrixData (G : LCS) (m : Type) [Fintype m] [DecidableEq m] where
  D : Matrix m m ℂ
  A : ∀ r, Fin (G.arity r) → Matrix.unitaryGroup m ℂ
  Y : Fin G.vars → Matrix.unitaryGroup m ℂ
  unit : Measurement.mass D = 1
  aInv : ∀ r i, A r i * A r i = 1
  bInv : ∀ j, Y j * Y j = 1
  comm : ∀ r i j, A r i * A r j = A r j * A r i
  parity : ∀ r, Measurement.product (fun i => (A r i).val) = Measurement.signed (G.rhs r) 1


private theorem reverse_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (A : ι → Op E) (hc : ∀ i j v, A i (A j v) = A j (A i v))
    (l : List ι) (v : E) : (l.reverse.map A).prod v = (l.map A).prod v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.map_cons, List.prod_cons, Module.End.mul_apply,
      Module.End.mul_apply, ih, prod_comm _ _ (hc i)]

private theorem left_product {k : ℕ} (A : Fin k → Matrix m m ℂ) (v : Matrix m m ℂ) :
    ((List.finRange k).map (fun i => left (A i))).prod v = Measurement.product A * v := by
  induction k with
  | zero => rw [Measurement.product, Matrix.one_mul]; rfl
  | succ k ih =>
    rw [List.finRange_succ_eq_map, List.map_cons, List.map_map, List.prod_cons,
      Module.End.mul_apply, Measurement.product, left_apply, Matrix.mul_assoc]
    exact congrArg (fun T => A 0 * T) (ih (fun i => A i.succ))

namespace MatrixData
variable (M : MatrixData G m)

def error (r : Fin G.rows) (i : Fin (G.arity r)) :=
  Disagreement.loss M.D (M.A r i).val (M.Y (G.port r i)).val

def loss (r : Fin G.rows) := 𝔼 i, M.error r i

theorem normalized : ‖M.D‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, HS.sq_trace, one_pow]
  exact M.unit

include M in
theorem positive : 0 < Fintype.card m := by
  by_contra! hc
  have he : IsEmpty m := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)
  have hu := M.unit
  simp [Measurement.mass, Matrix.trace] at hu

theorem identity (r : Fin G.rows) (i : Fin (G.arity r)) :
    ‖M.D * (M.Y (G.port r i)).val - (M.A r i).val * M.D‖^2 = 4 * M.error r i := by
  rw [norm_sub_rev]
  exact Disagreement.identity M.D (Disagreement.as_reflection (M.aInv r i)) _

theorem error_nonneg (r : Fin G.rows) (i : Fin (G.arity r)) : 0 ≤ M.error r i :=
  nonneg_of_mul_nonneg_right ((M.identity r i) ▸ sq_nonneg _) (by norm_num : (0:ℝ) < 4)

theorem nonneg (r : Fin G.rows) : 0 ≤ M.loss r :=
  expect_nonneg fun i _ => M.error_nonneg r i

/-- Equation (204), before bounding the individual row loss by the block sum. -/
theorem estimate (h : ArityFour G) (r : Fin G.rows) (i : Fin (G.arity r)) :
    ‖M.D * (M.Y (G.port r i)).val - (M.A r i).val * M.D‖ ≤ 4 * Real.sqrt (M.loss r) := by
  have hs : (∑ j, M.error r j) = G.arity r * M.loss r := by
    simpa only [Fintype.card_fin, loss] using (Fintype.card_mul_expect (M.error r)).symm
  have hi : M.error r i ≤ ∑ j, M.error r j :=
    single_le_sum (fun j _ => M.error_nonneg r j) (mem_univ i)
  rw [hs] at hi
  have hk : (G.arity r : ℝ) ≤ 4 := by exact_mod_cast h r
  have h₀ := M.nonneg r
  have hb := hi.trans (mul_le_mul_of_nonneg_right hk h₀)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4 * Real.sqrt (M.loss r)),
    M.identity, mul_pow, Real.sq_sqrt h₀]
  linarith

theorem rowComm (r : Fin G.rows) (i j : Fin (G.arity r)) (v : Matrix m m ℂ) :
    left (M.A r i).val (left (M.A r j).val v) =
      left (M.A r j).val (left (M.A r i).val v) := by
  have hc : (M.A r i).val * (M.A r j).val = (M.A r j).val * (M.A r i).val :=
    congrArg Subtype.val (M.comm r i j)
  simp only [left_apply, ← Matrix.mul_assoc, hc]

def toReflection (h : ArityFour G) : ReflectionStrategy G (Matrix m m ℂ) where
  ψ := M.D
  A r i := left (M.A r i).val
  B j := right (M.Y j).val
  loss := M.loss
  normalized := M.normalized
  aInv r i v := by
    have ha : (M.A r i).val * (M.A r i).val = 1 := congrArg Subtype.val (M.aInv r i)
    rw [left_apply, left_apply, ← Matrix.mul_assoc, ha, Matrix.one_mul]
  bInv j v := by
    have hb : (M.Y j).val * (M.Y j).val = 1 := congrArg Subtype.val (M.bInv j)
    rw [right_apply, right_apply, Matrix.mul_assoc, hb, Matrix.mul_one]
  aContract r i v := (HS.left (M.A r i) v).le
  bContract j v := (HS.right (M.Y j) v).le
  cross _ _ _ _ := Matrix.mul_assoc _ _ _
  rowComm := M.rowComm
  parity r v := by
    rw [reverse_prod _ (M.rowComm r), left_product, M.parity]
    cases G.rhs r <;> simp [Measurement.signed]
  nonneg := M.nonneg
  estimate := M.estimate h

end MatrixData

open LinearTest.Rows LinearTest.BornSchmidt

/-- Repair illegal outcomes, retain the same Schmidt state, and bound the
resulting mean disagreement by the original rejection probability. -/
theorem fromPVM {d : m → ℝ} (hn : ∑ i, (d i)^2 = 1)
    {P : ∀ r : Fin G.rows, Answer G r → Measurement.Mat m}
    {Q : Fin G.vars → Bool → Measurement.Mat m}
    (hp : ∀ r, Measurement.PVM (P r)) (hq : ∀ j, Measurement.PVM (Q j)) {ε : ℝ}
    (he : 1 - (𝔼 t, 𝔼 i, win (Pure.state (Rows.diag d) (diag_unit hn))
      (asPOVM (hp (G.draw t))) (asPOVM (hq (G.port (G.draw t) i)))
      (accepts (G := G) (G.draw t) i)) ≤ ε) :
    ∃ M : MatrixData G m, (𝔼 t, M.loss (G.draw t)) ≤ ε := by
  choose a ha using fun r => legal_exists (G.positive r) (G.rhs r)
  let ref := fun (r : Fin G.rows) (j : Fin G.vars) =>
    row_reflections (hp r) (hq j) (Disagreement.schmidt_state hn) (G.rhs r) (a r) (ha r)
  let r₀ := G.draw (fun _ => false)
  let v₀ := G.port r₀ ⟨0, G.positive r₀⟩
  let M : MatrixData G m := {
    D := Rows.diag d
    A := fun r => alice (hp r) (G.rhs r) (a r)
    Y := fun j => bobUnit (hq j)
    unit := Disagreement.schmidt_state hn
    aInv := fun r => (ref r v₀).1
    bInv := fun j => (ref r₀ j).2.1
    comm := fun r => (ref r v₀).2.2.1
    parity := fun r => (ref r v₀).2.2.2.1 }
  refine ⟨M, le_trans ?_ he⟩
  let w (r : Fin G.rows) (i : Fin (G.arity r)) :=
    win (Pure.state (Rows.diag d) (diag_unit hn)) (asPOVM (hp r))
      (asPOVM (hq (G.port r i))) (accepts (G := G) r i)
  have h : (𝔼 t, 𝔼 i, (1 - w (G.draw t) i)) = 1 - (𝔼 t, 𝔼 i, w (G.draw t) i) := by
    have hh (t : Rows.Tape G) : (𝔼 _ : Fin (G.arity (G.draw t)), (1 : ℝ)) = 1 := by
      haveI : NeZero (G.arity (G.draw t)) := ⟨(G.positive _).ne'⟩
      exact Fintype.expect_const _
    simp only [expect_sub_distrib, hh, Fintype.expect_const]
  apply le_trans _ h.le
  apply expect_le_expect
  intro t _
  apply expect_le_expect
  intro i _
  exact (ref (G.draw t) (G.port (G.draw t) i)).2.2.2.2 i

/-- A common finite-dimensional pure state and two families of local reflections
for *every* strategy, including mixed states and POVMs. The loss inequality
is for the actual tape distribution, before conditioning on any block. -/
theorem extract (S : Strategy G) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (M : MatrixData G m),
      (𝔼 t, M.loss (G.draw t)) ≤ 1 - score S := by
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
  obtain ⟨d, L, R, _, hL, hR, hD, hm⟩ := CommonBasis.into_diagonal E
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
  refine ⟨_, _, _, fromPVM (G := G) normd hP hQ (sub_le_sub_left (hscore.trans ?_) 1)⟩
  apply expect_le_expect
  intro t _
  apply expect_le_expect
  intro i _
  exact (BornTransport.win (a := S.alice (G.draw t))
    (b := S.bob (G.port (G.draw t) i)) (A := asPOVM (hP (G.draw t)))
    (B := asPOVM (hQ (G.port (G.draw t) i))) hn (diag_unit normd) basis
    (cP (G.draw t)) (cQ (G.port (G.draw t) i))
    (accepts (G := G) (G.draw t) i)).le

end PZK.Projective
