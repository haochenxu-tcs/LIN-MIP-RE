import LinearTest.InternalChannel

/-! # Fixed walk lengths commute with passage to the trace Hilbert space -/
noncomputable section
namespace LinearTest.Internal
open Matrix Filter Center UniformSpace
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {J : Type} [Fintype J] [Nonempty J] {X : ℕ → Type} [∀ i, Fintype (X i)]
    {U : Ultrafilter ℕ}

private def coord (U : Ultrafilter ℕ) (X : ℕ → Type) [∀ i, Fintype (X i)] (i : ℕ) :
    Seq U X →ₗ[ℂ] Matrix (X i) (X i) ℂ where
  toFun A := A.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def into (U : Ultrafilter ℕ) (X : ℕ → Type) [∀ i, Fintype (X i)] :
    Seq U X →ₗ[ℂ] Space U X where
  toFun A := (A : Space U X)
  map_add' := Completion.coe_add
  map_smul' := Completion.coe_smul

section
variable {E F : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]

omit [Nonempty J] in
private theorem map_mean (f : E →ₗ[ℂ] F) (A : J → E) :
    f (mean A) = mean (fun j => f (A j)) := by
  rw [mean,mean,LinearMap.map_smul_of_tower,map_sum]

private theorem map_halfSum (f : E →ₗ[ℂ] F) (A B : E) :
    f (halfSum A B) = halfSum (f A) (f B) := by
  rw [halfSum,halfSum,LinearMap.map_smul_of_tower,map_add]

end

variable [∀ i, DecidableEq (X i)] {u : J → ∀ i, unitaryGroup (X i) ℂ}
    {P : Equations J}

def powerSeq (u : J → ∀ i, unitaryGroup (X i) ℂ) (a : ℕ → ℕ) (A : Seq U X) :
    Seq U X :=
  ⟨fun i => (lazyMatrix (fun j => u j i) ^ a i) (A.val i), by
    obtain ⟨R,hr,ha⟩ := A.property
    exact ⟨R,hr,fun i => power_bound _ _ (ha i)⟩⟩

theorem powerSeq_val (a : ℕ → ℕ) (A : Seq U X) (i : ℕ) :
    (powerSeq u a A).val i = (lazyMatrix (fun j => u j i) ^ a i) (A.val i) := rfl

private def pairSeq (v : ∀ i, unitaryGroup (X i) ℂ) (A : Seq U X) :=
  halfSum (halfSum A (conjSeq v A)) (halfSum A (conjSeq (fun i => (v i)⁻¹) A))

private theorem step_eq (A : Seq U X) :
    powerSeq u (fun _ => 1) A = mean (fun j => pairSeq (u j) A) := by
  apply Seq.ext
  intro i
  change _ = coord U X i (mean (fun j => pairSeq (u j) A))
  rw [powerSeq_val,pow_one,lazyMatrix_mean,map_mean]
  simp only [pairSeq,map_halfSum]
  rfl

omit [Fintype J] [Nonempty J] in
private theorem inverse_action (h : Solves (U : Filter ℕ) u P) (j : J) (A : Seq U X) :
    (conjSeq (fun i => (u j i)⁻¹) A : Space U X) =
      action h.multiplicative (PresentedGroup.of j)⁻¹ (A : Space U X) := by
  apply (action h.multiplicative (PresentedGroup.of j)).injective
  rw [← RelativeT.act_mul,mul_inv_cancel,map_one,h.conjugation,conjMap_coe]
  change (conjSeq (u j) (conjSeq (fun i => (u j i)⁻¹) A) : Space U X) = (A : Space U X)
  refine congrArg (fun B : Seq U X => (B : Space U X)) (Seq.ext _ _ (fun i => ?_))
  rw [conjSeq_val,conjSeq_val,← Adjoint.act_mul,mul_inv_cancel,Adjoint.act_one]

theorem Solves.walk_step (h : Solves (U : Filter ℕ) u P) (A : Seq U X) :
    (powerSeq u (fun _ => 1) A : Space U X) =
      lazyWalk (action h.multiplicative) PresentedGroup.of (A : Space U X) := by
  change into U X _ = _
  rw [step_eq,map_mean,lazyWalk]
  have he (j : J) : into U X (pairSeq (u j) A) =
      pairStep (action h.multiplicative) (PresentedGroup.of j) (A : Space U X) := by
    simp only [pairSeq,map_halfSum,pairStep,h.conjugation,conjMap_coe]
    exact congrArg (fun z : Space U X =>
      halfSum (halfSum (A : Space U X) (conjSeq (u j) A : Space U X))
        (halfSum (A : Space U X) z)) (inverse_action h j A)
  simp only [he]

theorem Solves.walk_power (h : Solves (U : Filter ℕ) u P) (a : ℕ) (A : Seq U X) :
    (powerSeq u (fun _ => a) A : Space U X) =
      (lazyWalk (action h.multiplicative) PresentedGroup.of)^[a] (A : Space U X) := by
  induction a with
  | zero =>
    have he : powerSeq u (fun _ => 0) A = A := by
      apply Seq.ext
      intro i
      rw [powerSeq_val,pow_zero]
      rfl
    rw [he]
    rfl
  | succ a ih =>
    have he : powerSeq u (fun _ => a.succ) A =
        powerSeq u (fun _ => 1) (powerSeq u (fun _ => a) A) := by
      apply Seq.ext
      intro i
      rw [powerSeq_val,powerSeq_val,powerSeq_val,pow_one,pow_succ',Module.End.mul_apply]
    rw [he,h.walk_step,ih,Function.iterate_succ_apply']

omit [∀ i, DecidableEq (X i)] in
theorem seq_norm_bound (A : Seq U X) {R : ℝ} (hr : 0 ≤ R) (ha : ∀ i, OpBound (A.val i) R) :
    ‖(A : Space U X)‖ ≤ R := by
  rw [Completion.norm_coe]
  refine le_of_tendsto (tendsto_norm A) (Eventually.of_forall fun i => ?_)
  rw [← norm_scaled]
  exact norm_scaled_le hr (ha i)

theorem Solves.mixing (h : Solves (U : Filter ℕ) u P)
    (hT : RelativeT.Property (Presented P) ⊤) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (a : ℕ) (A : Seq U X),
      dist (powerSeq u (fun _ => a) A : Space U X)
        (project (action h.multiplicative) (A : Space U X)) ≤ q^a * ‖(A : Space U X)‖ := by
  letI : Countable (Presented P) := countable_presented P
  obtain ⟨q,hq,hq',hm⟩ := walk_mixing (action h.multiplicative) hT
    (PresentedGroup.closure_range_of (relators P))
  refine ⟨q,hq,hq',fun a A => ?_⟩
  rw [h.walk_power,dist_eq_norm]
  exact hm a _

end LinearTest.Internal
