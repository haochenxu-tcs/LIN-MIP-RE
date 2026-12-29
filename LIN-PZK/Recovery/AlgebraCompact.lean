import Recovery.AlgebraQuant

/-! # Compactness of the space of possible orthogonalizations -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {I J m : Type} [Fintype I] [Fintype J] [Fintype m] [DecidableEq m]

theorem continuous_initial (i : I) :
    Continuous (fun V : I → Matrix m m ℂ => initialProj V i) :=
  (continuous_apply i).matrix_conjTranspose.matrix_mul (continuous_apply i)

theorem continuous_initial_sum :
    Continuous (fun V : I → Matrix m m ℂ => ∑ i, initialProj V i) :=
  continuous_finset_sum _ fun i _ => continuous_initial i

theorem isClosed_projection {X : Type} [TopologicalSpace X] {f : X → Matrix m m ℂ}
    (hf : Continuous f) : IsClosed {x | Projection (f x)} := by
  have h : {x | Projection (f x)} = {x | (f x)ᴴ=f x} ∩ {x | (f x)*(f x)=f x} := by
    ext x
    exact ⟨fun hx => ⟨hx.herm,hx.square⟩,fun hx => ⟨hx.1,hx.2⟩⟩
  rw [h]
  exact (isClosed_eq hf.matrix_conjTranspose hf).inter (isClosed_eq (hf.matrix_mul hf) hf)

private theorem all_closed {X : Type} {L : Sort*} [TopologicalSpace X] (p : X → L → Prop)
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem closed_families (q : I → Matrix m m ℂ) :
    IsClosed {V | Orthogonalizes q V} := by
  have h : {V | Orthogonalizes q V} =
      {V | ∀ i, Projection (initialProj V i)} ∩
      ({V | ∀ i, Projection (V i * (V i)ᴴ)} ∩
      ({V | ∀ i, V i * (V i)ᴴ * q i = V i * (V i)ᴴ} ∩
      ({V | ∀ i j, i ≠ j → initialProj V i * initialProj V j = 0} ∩
      {V | Projection (∑ i, initialProj V i)}))) := by
    ext V
    exact ⟨fun hv => ⟨hv.initial,hv.target,hv.sub,hv.orthogonal,hv.total⟩,
      fun hv => ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2⟩⟩
  rw [h]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact all_closed _ fun i => isClosed_projection (continuous_initial i)
  · exact all_closed _ fun i => isClosed_projection
      ((continuous_apply i).matrix_mul (continuous_apply i).matrix_conjTranspose)
  · exact all_closed _ fun i => isClosed_eq
      (((continuous_apply i).matrix_mul (continuous_apply i).matrix_conjTranspose).matrix_mul
        continuous_const)
      ((continuous_apply i).matrix_mul (continuous_apply i).matrix_conjTranspose)
  · exact all_closed _ fun i => all_closed _ fun j => all_closed _ fun _ =>
      isClosed_eq ((continuous_initial i).matrix_mul (continuous_initial j)) continuous_const
  · exact isClosed_projection continuous_initial_sum

theorem compact_families (q : I → Matrix m m ℂ) :
    IsCompact {V | Orthogonalizes q V} := by
  letI : ProperSpace (I → Matrix m m ℂ) := FiniteDimensional.proper ℂ _
  refine (isCompact_closedBall (0:I → Matrix m m ℂ)
    (Real.sqrt (Fintype.card m))).of_isClosed_subset (closed_families q) ?_
  intro V hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg _),HS.sq_trace]
  exact tr_below_one (hv.initial i)

theorem continuous_defect (u : J → unitaryGroup m ℂ) :
    Continuous (totalDefect (I:=I) u) := by
  unfold totalDefect defect
  refine continuous_finset_sum _ fun i _ => Continuous.div_const ?_ _
  refine continuous_finset_sum _ fun j _ => Continuous.pow (Continuous.norm ?_) _
  exact (continuous_const.matrix_mul (continuous_apply i)).sub
    ((continuous_apply i).matrix_mul continuous_const)

theorem continuous_loss :
    Continuous (fun V : I → Matrix m m ℂ => (1-∑ i, initialProj V i).trace.re) := by
  exact Complex.continuous_re.comp (continuous_const.sub continuous_initial_sum).matrix_trace

end LinearTest.Internal.Improvement
