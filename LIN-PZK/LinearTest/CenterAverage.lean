import LinearTest.CenterUnitary
import LinearTest.Adjoint
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Fixed points in the closed convex hull of the conjugation orbit (P L.2)

This gives the estimate for averaging over the entire unitary group of a
finite matrix subalgebra without postulating a block decomposition or a
Haar integral. The parallelogram law forces the minimum-norm point to be
fixed. One orbit element controls the distance up to an absolute factor.
-/
noncomputable section
namespace LinearTest.Center
open Matrix Adjoint
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

private theorem fixed_hull {G I : Type} [Group G] [Fintype I]
    (ρ : G →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I))
    (P : G → Prop) (hone : P 1) (hmul : ∀ g h, P g → P h → P (g*h))
    (v : EuclideanSpace ℂ I) :
    ∃ w, (∀ g, P g → ρ g w = w) ∧
      (∀ K : Set (EuclideanSpace ℂ I), IsClosed K → Convex ℝ K →
        (∀ g, P g → ρ g v ∈ K) → w ∈ K) ∧
      ∃ g, P g ∧ ‖v - w‖ ≤ 2 * ‖ρ g v - v‖ := by
  let S := {x : EuclideanSpace ℂ I | ∃ g, P g ∧ ρ g v = x}
  let H := closure (convexHull ℝ S)
  have hs (g : G) (hg : P g) : ρ g v ∈ H :=
    subset_closure (subset_convexHull ℝ S ⟨g,hg,rfl⟩)
  have hcl : IsClosed H := isClosed_closure
  have hco : Convex ℝ H := (convex_convexHull ℝ S).closure
  have hmin (K : Set (EuclideanSpace ℂ I)) (hc : IsClosed K) (hk : Convex ℝ K)
      (ha : ∀ g, P g → ρ g v ∈ K) : H ⊆ K :=
    closure_minimal (convexHull_min (by rintro _ ⟨g,hg,rfl⟩; exact ha g hg) hk) hc
  obtain ⟨w,hw,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_,hs 1 hone⟩ hcl.isComplete hco 0
  simp only [zero_sub,norm_neg] at he
  have hwmin (x : EuclideanSpace ℂ I) (hx : x ∈ H) : ‖w‖ ≤ ‖x‖ := by
    rw [he]
    have hb : BddBelow (Set.range (fun z : H => ‖z.val‖)) :=
      ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hb (⟨x,hx⟩ : H)
  refine ⟨w,?_,fun K hc hk ha => hmin K hc hk ha hw,?_⟩
  · intro g hg
    have hgw : ρ g w ∈ H := by
      refine hmin ((ρ g) ⁻¹' H) (hcl.preimage (ρ g).continuous)
        (hco.linear_preimage (ρ g).toLinearEquiv.toLinearMap) ?_ hw
      intro h hh
      have hm := hs (g*h) (hmul g h hg hh)
      rw [map_mul] at hm
      exact hm
    have hhalf := hwmin _ (hco.midpoint_mem hgw hw)
    rw [midpoint_eq_smul_add, norm_smul, invOf_eq_inv, norm_inv, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2)] at hhalf
    have hp := parallelogram_law_with_norm ℝ (ρ g w) w
    rw [(ρ g).norm_map] at hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith only [hp, pow_le_pow_left₀ (norm_nonneg _) hhalf 2, norm_nonneg (ρ g w - w)]))
  · by_contra! hx
    have hball : w ∈ Metric.closedBall v (‖v-w‖/2) := by
      apply hmin _ Metric.isClosed_closedBall (convex_closedBall _ _) _ hw
      intro g hg
      rw [Metric.mem_closedBall,dist_eq_norm]
      linarith only [hx g hg]
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hball
    linarith only [hball, hx 1 hone, norm_nonneg (ρ 1 v - v)]

variable {X : Type} [Fintype X] [DecidableEq X]

private def vecLin : Matrix X X ℂ →ₗ[ℂ] EuclideanSpace ℂ (X × X) where
  toFun := vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


/-- The operator bound in the column representation. In particular,
choosing Y supported in one column gives the bound on that vector. -/
def OpBound (M : Matrix X X ℂ) (R : ℝ) : Prop :=
  ∀ Y : Matrix X X ℂ, ‖M * Y‖ ≤ R * ‖Y‖

theorem unitary_bound (V : unitaryGroup X ℂ) : OpBound V.val 1 := by
  intro Y
  rw [HS.left,one_mul]

private def rightLin (Y : Matrix X X ℂ) :
    EuclideanSpace ℂ (X × X) →ₗ[ℂ] EuclideanSpace ℂ (X × X) where
  toFun w := vec (mat w * Y)
  map_add' v w := by
    change vec ((mat v + mat w) * Y) = _
    rw [Matrix.add_mul]
    rfl
  map_smul' a v := by
    change vec ((a • mat v) * Y) = _
    rw [Matrix.smul_mul]
    rfl

/-- A matrix commuting with C, obtained in the closed convex hull of
the orbit, remains in C if the original matrix belonged to C. -/
theorem average_bound (C : Subalgebra ℂ (Matrix X X ℂ)) (hstar : ∀ B ∈ C, Bᴴ ∈ C)
    (A : Matrix X X ℂ) :
    ∃ W, (∀ B ∈ C, Commute W B) ∧ (A ∈ C → W ∈ C) ∧
      (∀ R, OpBound A R → OpBound W R) ∧
      ∃ U : unitaryGroup X ℂ, U.val ∈ C ∧ ‖A - W‖ ≤ 2 * ‖U.val * A - A * U.val‖ := by
  obtain ⟨w,hw,hk,U,hu,he⟩ := fixed_hull rep (fun U => U.val ∈ C)
    C.one_mem (fun _ _ hu hv => C.mul_mem hu hv) (vec A)
  refine ⟨mat w,commute_of_unitaries C (mat w) hstar ?_,?_,?_,U,hu,?_⟩
  · intro V hv
    have hz := norm_move V (mat w)
    rw [vec_mat,hw V hv,sub_self,norm_zero] at hz
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz.symm)).symm
  · intro ha
    let D := C.toSubmodule.map (vecLin (X := X))
    have hd : w ∈ D := by
      refine hk D D.closed_of_finiteDimensional (D.restrictScalars ℝ).convex ?_
      intro V hv
      refine ⟨act V A, C.mul_mem (C.mul_mem hv ha) (hstar V.val hv), rfl⟩
    obtain ⟨B,hb,rfl⟩ := hd
    exact hb
  · intro R hr Y
    let D := Metric.closedBall (0 : EuclideanSpace ℂ (X × X)) (R * ‖Y‖)
    have hv : rightLin Y w ∈ D := by
      refine hk ((rightLin Y) ⁻¹' D)
        (Metric.isClosed_closedBall.preimage (rightLin Y).continuous_of_finiteDimensional)
        ((convex_closedBall _ _).linear_preimage (rightLin Y)) ?_
      intro V _
      change vec (act V A * Y) ∈ D
      rw [Metric.mem_closedBall,dist_zero_right,norm_vec,act,Matrix.mul_assoc,Matrix.mul_assoc,HS.left]
      simpa only [HS.left] using hr ((V⁻¹).val * Y)
    change vec (mat w * Y) ∈ D at hv
    rwa [Metric.mem_closedBall,dist_zero_right,norm_vec] at hv
  · rw [norm_move] at he
    rw [← norm_vec (A - mat w)]
    change ‖vec A - vec (mat w)‖ ≤ _
    rwa [vec_mat]


/-- A matrix commuting with C, obtained in the closed convex hull of
the orbit, remains in C if the original matrix belonged to C. -/
theorem average (C : Subalgebra ℂ (Matrix X X ℂ)) (hstar : ∀ B ∈ C, Bᴴ ∈ C)
    (A : Matrix X X ℂ) :
    ∃ W, (∀ B ∈ C, Commute W B) ∧ (A ∈ C → W ∈ C) ∧
      ∃ U : unitaryGroup X ℂ, U.val ∈ C ∧ ‖A - W‖ ≤ 2 * ‖U.val * A - A * U.val‖ := by
  obtain ⟨W,hw,hm,_,he⟩ := average_bound C hstar A
  exact ⟨W,hw,hm,he⟩

end LinearTest.Center
