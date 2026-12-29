import Branches
import Projective

/-!
# Sequential local measurements as tensor strategies

The outcome operator is the ordered product of Kraus operators. A separate
lemma sums the effects over all outcomes producing a given report. No pair
of measurements on the same side needs to commute.
-/

noncomputable section
namespace PZK.Sequential
open LinearTest LinearTest.Game Matrix Finset PZK.Operators PZK.Branches PZK.Projective
open scoped Matrix Kronecker ComplexOrder BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {m : Type} [Fintype m] [DecidableEq m] {n : ℕ}
abbrev Mat (m : Type) := Matrix m m ℂ
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Later projectors act on the left of earlier ones. -/
def kraus (F : Fin n → Bool → Mat m) (a : Bits n) :=
  ((List.finRange n).reverse.map fun i => F i (a i)).prod

theorem kraus_cons (F : Fin (n+1) → Bool → Mat m) (a : Bits (n+1)) :
    kraus F a = kraus (fun i => F i.succ) (fun i => a i.succ) * F 0 (a 0) := by
  simp [kraus, List.finRange_succ, Function.comp_def]

theorem normalize {F : Fin n → Bool → Mat m} (hF : ∀ i, Measurement.PVM (F i)) :
    ∑ a : Bits n, (kraus F a)ᴴ * kraus F a = 1 := by
  induction n with
  | zero => simp [kraus]
  | succ n ih =>
    let T (i : Fin n) := F i.succ
    have ht := ih (F := T) (fun i => hF i.succ)
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type]
    refine Eq.trans ?_ (hF 0).total
    apply Finset.sum_congr rfl
    intro b _
    change ∑ a : Bits n, (kraus F (Fin.cons b a))ᴴ * kraus F (Fin.cons b a) = _
    have step (a : Bits n) : kraus F (Fin.cons b a) = kraus T a * F 0 b := by
      rw [kraus_cons]
      simp [T]
    simp only [step, conjTranspose_mul, (hF 0).herm, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (kraus T _)ᴴ, ← Finset.mul_sum, ← Finset.sum_mul, ht,
      Matrix.one_mul, (hF 0).idem]

def sequence {F : Fin n → Bool → Mat m} (hF : ∀ i, Measurement.PVM (F i)) :
    POVM m (Bits n) where
  effect a := (kraus F a)ᴴ * kraus F a
  positive _ := posSemidef_conjTranspose_mul_self _
  complete := normalize hF

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

omit [Fintype X] [DecidableEq m] in
private theorem psd_sum (s : Finset X) (M : X → Mat m) (h : ∀ x, (M x).PosSemidef) :
    (∑ x ∈ s, M x).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PosSemidef.zero : (0 : Mat m).PosSemidef)
  | insert x s hx ih => rw [sum_insert hx]; exact (h x).add ih

/-- Coarse-graining according to a deterministic local answer function. -/
def report (P : POVM m X) (f : X → A) : POVM m A where
  effect a := ∑ x, if f x = a then P.effect x else 0
  positive a := by
    apply psd_sum
    intro x
    split
    · exact P.positive x
    · exact PosSemidef.zero
  complete := by
    rw [Finset.sum_comm]
    simpa using P.complete

omit [Fintype m] [DecidableEq m] in
private theorem tensor_sums (M : X → Mat m) (N : Y → Mat m) :
    (∑ x, M x) ⊗ₖ (∑ y, N y) = ∑ x, ∑ y, M x ⊗ₖ N y := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem report_born (ρ : State (m × m)) (P : POVM m X) (Q : POVM m Y)
    (f : X → A) (g : Y → B) (a : A) (b : B) :
    born ρ (report P f) (report Q g) a b =
      ∑ x, ∑ y, if (f x, g y) = (a,b) then born ρ P Q x y else 0 := by
  simp only [born, report, tensor_sums, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : f x = a <;> by_cases hy : g y = b <;> simp [hx, hy]

theorem report_loss (ρ : State (m × m)) (P : POVM m X) (Q : POVM m Y)
    (f : X → A) (g : Y → B) (accept : A → B → Bool) :
    1 - win ρ (report P f) (report Q g) accept =
      ∑ z : X × Y, if accept (f z.1) (g z.2) then 0 else born ρ P Q z.1 z.2 := by
  let q (i : A × B) := accept i.1 i.2
  let w (i : A × B) := born ρ (report P f) (report Q g) i.1 i.2
  have h : 1 - win ρ (report P f) (report Q g) accept =
      ∑ i : A × B, if q i then 0 else w i := by
    rw [Fintype.sum_prod_type, ← born_total ρ (report P f) (report Q g), win,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    cases h : accept a b <;> simp [q, w, h]
  rw [h]
  have step (i : A × B) :
      (if q i then 0 else w i) =
      ∑ z : X × Y, if (f z.1, g z.2) = i then
        (if q i then 0 else born ρ P Q z.1 z.2) else 0 := by
    rw [Fintype.sum_prod_type]
    cases i with
    | mk a b =>
      cases hq : q (a,b) <;> simp only [hq, Bool.false_eq_true, ↓reduceIte, w, report_born]
      simp
  simp_rw [step]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [sum_ite_eq, if_pos (mem_univ _)]

/-- The Frobenius norm of the joint branch vector is exactly its Born weight. -/
theorem sequence_born {D : Mat m} (hd : Measurement.mass D = 1)
    {k : ℕ} {F : Fin n → Bool → Mat m} {H : Fin k → Bool → Mat m}
    (hF : ∀ i, Measurement.PVM (F i)) (hH : ∀ i, Measurement.PVM (H i))
    (a : Bits n) (b : Bits k) :
    born (BornSchmidt.pureState D hd) (sequence hF) (sequence hH) a b =
      ‖kraus F a * D * (kraus H b)ᵀ‖ ^ 2 := by
  let T := kraus F a ⊗ₖ kraus H b
  have he : Tᴴ * T = (sequence hF).effect a ⊗ₖ (sequence hH).effect b := by
    unfold T
    rw [BornTransport.tensor_adjoint, ← mul_kronecker_mul]
    rfl
  change (Game.flatten D * (Game.flatten D)ᴴ *
    ((sequence hF).effect a ⊗ₖ (sequence hH).effect b)).trace.re = _
  rw [← he, Matrix.mul_assoc, trace_mul_comm (Game.flatten D), Matrix.mul_assoc,
    Matrix.mul_assoc Tᴴ, ← Matrix.mul_assoc (Game.flatten D)ᴴ, ← conjTranspose_mul]
  unfold T
  rw [Game.flatten_action, Game.flatten_trace, Complex.ofReal_re, HS.sq_trace]
  rfl

omit [Fintype m] in
private theorem project_val (T : Mat m) (b : Bool) :
    Measurement.proj T b = (1 / 2 : ℝ) • (1 + sign b • T) := by
  rw [← Complex.coe_smul]
  cases b <;> simp [Measurement.proj, Measurement.signed, sign]

theorem project_left (T v : Mat m) (b : Bool) :
    project (left T) b v = Measurement.proj T b * v := by
  rw [project_apply, left_apply, project_val, Matrix.smul_mul, Matrix.add_mul,
    Matrix.one_mul, Matrix.smul_mul]

theorem project_right (T v : Mat m) (b : Bool) :
    project (right T) b v = v * (Measurement.bob T b)ᵀ := by
  rw [project_apply, right_apply, Measurement.bob, transpose_transpose, project_val,
    Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]

theorem action_left (T : Fin n → Mat m) (a : Bits n) (v : Mat m) :
    ((List.finRange n).reverse.map fun i => project (left (T i)) (a i)).prod v =
      kraus (fun i => Measurement.proj (T i)) a * v := by
  induction n generalizing v with
  | zero => simp [kraus]
  | succ n ih =>
    rw [kraus_cons, List.finRange_succ, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, Module.End.mul_apply,
      project_left, ← List.map_reverse, List.map_map, Matrix.mul_assoc]
    exact ih (fun i => T i.succ) (fun i => a i.succ) _

theorem action_right (T : Fin n → Mat m) (a : Bits n) (v : Mat m) :
    ((List.finRange n).reverse.map fun i => project (right (T i)) (a i)).prod v =
      v * (kraus (fun i => Measurement.bob (T i)) a)ᵀ := by
  induction n generalizing v with
  | zero => simp [kraus]
  | succ n ih =>
    rw [kraus_cons, List.finRange_succ, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, Module.End.mul_apply,
      project_right, ← List.map_reverse, List.map_map, transpose_mul, ← Matrix.mul_assoc]
    exact ih (fun i => T i.succ) (fun i => a i.succ) _

end PZK.Sequential
