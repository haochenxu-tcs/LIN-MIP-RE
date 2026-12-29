import LinearTest.InternalExact
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Normalized trace Hilbert space of a sequence of matrix algebras

We first take *uniformly operator bounded* sequences. The Hilbert space
completion identifies vectors at zero normalized Hilbert–Schmidt distance.
This order matters when implementing asymptotic relations.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Center Filter UniformSpace
open scoped Matrix Topology InnerProductSpace ComplexConjugate
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

section Single
variable {n : Type} [Fintype n]

def scaled (A : Matrix n n ℂ) :=
  ((Real.sqrt (Fintype.card n : ℝ))⁻¹ : ℝ) • vec A

theorem norm_scaled (A : Matrix n n ℂ) :
    ‖scaled A‖ = ‖A‖ / Real.sqrt (Fintype.card n : ℝ) := by
  rw [scaled, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_vec, div_eq_inv_mul]

theorem norm_scaled_le {A : Matrix n n ℂ} {R : ℝ}
    (hr : 0 ≤ R) (ha : OpBound A R) : ‖scaled A‖ ≤ R := by
  classical
  rw [norm_scaled]
  cases isEmpty_or_nonempty n with
  | inl ht => simpa using hr
  | inr ht =>
    apply (div_le_iff₀ (by positivity)).2
    have ht : ‖(1 : Matrix n n ℂ)‖ = Real.sqrt (Fintype.card n : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), HS.sq_trace]
      simp
    simpa only [Matrix.mul_one, ht] using ha 1

end Single

def bounded (_U : Ultrafilter ℕ) (X : ℕ → Type) [∀ i, Fintype (X i)] :
    Submodule ℂ (∀ i, Matrix (X i) (X i) ℂ) where
  carrier := {A | ∃ R : ℝ, 0 ≤ R ∧ ∀ i, OpBound (A i) R}
  zero_mem' := ⟨0, le_rfl, fun i Y => by simp⟩
  add_mem' := by
    rintro A B ⟨R,hr,ha⟩ ⟨S,hs,hb⟩
    refine ⟨R+S, add_nonneg hr hs, fun i Y => ?_⟩
    rw [Pi.add_apply, Matrix.add_mul, add_mul]
    exact (norm_add_le ..).trans (add_le_add (ha i Y) (hb i Y))
  smul_mem' := by
    rintro z A ⟨R,hr,ha⟩
    refine ⟨‖z‖*R, mul_nonneg (norm_nonneg _) hr, fun i Y => ?_⟩
    rw [Pi.smul_apply, Matrix.smul_mul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha i Y) (norm_nonneg _)

def Seq (U : Ultrafilter ℕ) (X : ℕ → Type) [∀ i, Fintype (X i)] := ↥(bounded U X)

variable {U : Ultrafilter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)]

instance : AddCommGroup (Seq U X) := inferInstanceAs (AddCommGroup ↥(bounded U X))
instance : Module ℂ (Seq U X) := inferInstanceAs (Module ℂ ↥(bounded U X))
def Seq.val (A : Seq U X) : ∀ i, Matrix (X i) (X i) ℂ := Subtype.val A
theorem Seq.property (A : Seq U X) : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, OpBound (A.val i) R :=
  Subtype.property A

private theorem tendsto_inner (A B : Seq U X) :
    Tendsto (fun i => ⟪scaled (A.val i), scaled (B.val i)⟫_ℂ) (U : Filter ℕ)
      (𝓝 (limUnder (U : Filter ℕ) fun i => ⟪scaled (A.val i), scaled (B.val i)⟫_ℂ)) := by
  obtain ⟨R,hr,ha⟩ := A.property
  obtain ⟨S,hs,hb⟩ := B.property
  let f := fun i => ⟪scaled (A.val i), scaled (B.val i)⟫_ℂ
  obtain ⟨a,_,ht⟩ := (isCompact_closedBall (0:ℂ) (R*S)).ultrafilter_le_nhds
    (U.map f) (by
      rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
      refine Eventually.of_forall fun i => ?_
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (norm_inner_le_norm ..).trans (mul_le_mul (norm_scaled_le hr (ha i))
        (norm_scaled_le hs (hb i)) (norm_nonneg _) hr))
  rw [Ultrafilter.coe_map] at ht
  have ht' : Tendsto f (U : Filter ℕ) (𝓝 a) := ht
  rwa [ht'.limUnder_eq]

def traceCore (U : Ultrafilter ℕ) (X : ℕ → Type) [∀ i, Fintype (X i)] :
    PreInnerProductSpace.Core ℂ (Seq U X) where
  inner A B := limUnder (U : Filter ℕ) fun i => ⟪scaled (A.val i), scaled (B.val i)⟫_ℂ
  conj_inner_symm x y := by
    apply tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (tendsto_inner y x))
    simpa only [Function.comp_def,inner_conj_symm] using tendsto_inner x y
  re_inner_nonneg x := by
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (tendsto_inner x x))
      (Eventually.of_forall fun i => ?_)
    exact inner_self_nonneg (𝕜:=ℂ) (x:=scaled (x.val i))
  add_left x y z := by
    apply tendsto_nhds_unique (tendsto_inner (x+y) z)
    refine ((tendsto_inner x z).add (tendsto_inner y z)).congr' (Eventually.of_forall fun i => ?_)
    change _ = ⟪((Real.sqrt (Fintype.card (X i) : ℝ))⁻¹ : ℝ) •
      (vec (x.val i) + vec (y.val i)), scaled (z.val i)⟫_ℂ
    rw [smul_add,inner_add_left]
    rfl
  smul_left x y r := by
    apply tendsto_nhds_unique (tendsto_inner (r • x) y)
    refine ((tendsto_inner x y).const_mul (conj r)).congr' (Eventually.of_forall fun i => ?_)
    change _ = ⟪((Real.sqrt (Fintype.card (X i) : ℝ))⁻¹ : ℝ) •
      (r • vec (x.val i)), scaled (y.val i)⟫_ℂ
    rw [smul_comm,inner_smul_left]
    rfl

instance : SeminormedAddCommGroup (Seq U X) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (traceCore U X)

instance : InnerProductSpace ℂ (Seq U X) :=
  letI : NormedSpace ℂ (Seq U X) := @InnerProductSpace.Core.toSeminormedSpace ℂ _ _ _ _
    (traceCore U X)
  { traceCore U X with norm_sq_eq_re_inner := fun x => Real.sq_sqrt ((traceCore U X).re_inner_nonneg x) }

theorem tendsto_norm (A : Seq U X) :
    Tendsto (fun i => ‖A.val i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) (U : Filter ℕ)
      (𝓝 ‖A‖) := by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ)]
  refine ((Complex.continuous_re.tendsto _).comp (tendsto_inner A A)).sqrt.congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [← norm_scaled, norm_eq_sqrt_re_inner (𝕜:=ℂ)]
  rfl

abbrev Space (U : Ultrafilter ℕ) (X : ℕ → Type) [∀ i, Fintype (X i)] :=
  Completion (Seq U X)

theorem coe_eq_iff (A B : Seq U X) :
    (A : Space U X) = (B : Space U X) ↔
    Tendsto (fun i => ‖A.val i - B.val i‖ / Real.sqrt (Fintype.card (X i) : ℝ))
      (U : Filter ℕ) (𝓝 0) := by
  rw [← sub_eq_zero, ← Completion.coe_sub, ← norm_eq_zero, Completion.norm_coe]
  constructor
  · intro he
    rw [← he]
    exact tendsto_norm (A-B)
  · exact fun ht => tendsto_nhds_unique (tendsto_norm (A-B)) ht

end LinearTest.Internal
