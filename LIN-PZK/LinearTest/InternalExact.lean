import LinearTest.InternalBridge
import LinearTest.AdjointFilter

/-! # Coordinate commutants of exact representations of a Kazhdan group

The group need not be finite, and its exact representations can have
unbounded dimension. This is a special case of the internality issue,
not a stability statement for approximate representations.
-/

noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Filter Center Frame
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {G : Type} [Group G]
section Convex
private theorem fixed_hull {I : Type} [Fintype I]
    (ρ : G →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I))
    (v : EuclideanSpace ℂ I) :
    ∃ w, (∀ g, ρ g w = w) ∧
      (∀ K : Set (EuclideanSpace ℂ I), IsClosed K → Convex ℝ K →
        (∀ g, ρ g v ∈ K) → w ∈ K) ∧
      ∃ g, ‖v - w‖ ≤ 2 * ‖ρ g v - v‖ := by
  let S := {x : EuclideanSpace ℂ I | ∃ g, ρ g v = x}
  let H := closure (convexHull ℝ S)
  have hs (g : G) : ρ g v ∈ H :=
    subset_closure (subset_convexHull ℝ S ⟨g,rfl⟩)
  have hcl : IsClosed H := isClosed_closure
  have hco : Convex ℝ H := (convex_convexHull ℝ S).closure
  have hmin (K : Set (EuclideanSpace ℂ I)) (hc : IsClosed K) (hk : Convex ℝ K)
      (ha : ∀ g, ρ g v ∈ K) : H ⊆ K :=
    closure_minimal (convexHull_min (by rintro _ ⟨g,rfl⟩; exact ha g) hk) hc
  obtain ⟨w,hw,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_,hs 1⟩ hcl.isComplete hco 0
  simp only [zero_sub,norm_neg] at he
  have hwmin (x : EuclideanSpace ℂ I) (hx : x ∈ H) : ‖w‖ ≤ ‖x‖ := by
    rw [he]
    have hb : BddBelow (Set.range (fun z : H => ‖z.val‖)) :=
      ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hb (⟨x,hx⟩ : H)
  refine ⟨w,?_,fun K hc hk ha => hmin K hc hk ha hw,?_⟩
  · intro g
    have hgw : ρ g w ∈ H := by
      refine hmin ((ρ g) ⁻¹' H) (hcl.preimage (ρ g).continuous)
        (hco.linear_preimage (ρ g).toLinearEquiv.toLinearMap) ?_ hw
      intro h
      have hm := hs (g*h)
      rw [map_mul] at hm
      exact hm
    have hhalf := hwmin _ (hco.midpoint_mem hgw hw)
    rw [midpoint_eq_smul_add, norm_smul, invOf_eq_inv, norm_inv, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2)] at hhalf
    have hp := parallelogram_law_with_norm ℝ (ρ g w) w
    rw [(ρ g).norm_map] at hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith only [hp, pow_le_pow_left₀ (norm_nonneg _) hhalf 2, norm_nonneg (ρ g w - w)]))
  · by_contra hneg
    have hx (g : G) : 2 * ‖ρ g v - v‖ < ‖v - w‖ := lt_of_not_ge fun hm => hneg ⟨g,hm⟩
    have hball : w ∈ Metric.closedBall v (‖v-w‖/2) := by
      apply hmin _ Metric.isClosed_closedBall (convex_closedBall _ _) _ hw
      intro g
      rw [Metric.mem_closedBall,dist_eq_norm]
      linarith only [hx g]
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hball
    linarith only [hball, hx 1, norm_nonneg (ρ 1 v - v)]

variable {X : Type} [Fintype X] [DecidableEq X]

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


def exactAlgebra (ρ : G →* unitaryGroup X ℂ) :=
  Subalgebra.centralizer ℂ (Set.range (fun g => (ρ g).val))

theorem exactAlgebra_iff {ρ : G →* unitaryGroup X ℂ} {A : Matrix X X ℂ} :
    A ∈ exactAlgebra ρ ↔ ∀ g, (ρ g).val * A = A * (ρ g).val := by
  constructor
  · intro ha g
    exact ha _ ⟨g,rfl⟩
  · rintro h _ ⟨g,rfl⟩
    exact h g

theorem exactAlgebra_star (ρ : G →* unitaryGroup X ℂ) :
    ∀ A ∈ exactAlgebra ρ, Aᴴ ∈ exactAlgebra ρ := by
  intro A ha
  refine exactAlgebra_iff.mpr fun g => ?_
  have h := congrArg conjTranspose (exactAlgebra_iff.mp ha g⁻¹).symm
  rw [conjTranspose_mul,conjTranspose_mul,map_inv] at h
  change (ρ g).valᴴᴴ * Aᴴ = Aᴴ * (ρ g).valᴴᴴ at h
  rwa [conjTranspose_conjTranspose] at h

theorem exact_average (ρ : G →* unitaryGroup X ℂ) (A : Matrix X X ℂ) :
    ∃ W ∈ exactAlgebra ρ, (∀ R, OpBound A R → OpBound W R) ∧
      ∃ g : G, ‖A - W‖ ≤ 2 * ‖(ρ g).val * A - A * (ρ g).val‖ := by
  obtain ⟨w,hw,hk,g,he⟩ := fixed_hull (rep.comp ρ) (vec A)
  refine ⟨mat w, exactAlgebra_iff.mpr (fun h => ?_), ?_, g, ?_⟩
  · have hz := norm_move (ρ h) (mat w)
    have hc : rep (ρ h) w = w := hw h
    rw [vec_mat,hc,sub_self,norm_zero] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
  · intro R hr Y
    let D := Metric.closedBall (0 : EuclideanSpace ℂ (X × X)) (R * ‖Y‖)
    have hv : rightLin Y w ∈ D := by
      refine hk ((rightLin Y) ⁻¹' D)
        (Metric.isClosed_closedBall.preimage (rightLin Y).continuous_of_finiteDimensional)
        ((convex_closedBall _ _).linear_preimage (rightLin Y)) ?_
      intro h
      let V := ρ h
      change vec (act V A * Y) ∈ D
      rw [Metric.mem_closedBall,dist_zero_right,norm_vec,act,Matrix.mul_assoc,Matrix.mul_assoc,HS.left]
      simpa only [HS.left] using hr ((V⁻¹).val * Y)
    change vec (mat w * Y) ∈ D at hv
    rwa [Metric.mem_closedBall,dist_zero_right,norm_vec] at hv
  · rw [MonoidHom.comp_apply,norm_move] at he
    rw [← norm_vec (A - mat w)]
    change ‖vec A - vec (mat w)‖ ≤ _
    rwa [vec_mat]



end Convex

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {l : Filter ℕ} {J : Type}

theorem exact_first [Countable G] (h : RelativeT.Property G ⊤) (s : J → G)
    (hs : Subgroup.closure (Set.range s) = ⊤)
    (ρ : ∀ i, G →* unitaryGroup (X i) ℂ) :
    First l (fun i => exactAlgebra (ρ i)) (fun j i => ρ i (s j)) := by
  intro R V hV
  constructor
  · rintro ⟨_,A,ha,_,ht⟩ j
    have hc : Tendsto (fun i => ‖(ρ i (s j)).val * V i - V i * (ρ i (s j)).val‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0) := by
      have hb := ht.const_mul 2
      rw [mul_zero] at hb
      refine squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ hb
      intro i
      rw [← mul_div_assoc]
      have hm := (unitary_bound (ρ i (s j))).commutator
        (W := A i) (exactAlgebra_iff.mp (ha i) (s j)).symm (V i)
      rw [mul_one] at hm
      exact div_le_div_of_nonneg_right hm (Real.sqrt_nonneg _)
    exact hc.congr' (Eventually.of_forall fun i => by rw [norm_sub_rev])
  · intro hc
    choose A ha hb g he using fun i => exact_average (ρ i) (V i)
    have hu := adjoint_uniform_filter (l := l) h hs ρ V
      (fun i => (Real.sqrt (Fintype.card (X i) : ℝ))⁻¹) (by
        rintro _ ⟨j,rfl⟩
        simp_rw [← div_eq_inv_mul,norm_sub_rev (_ * V _)]
        exact hc j) g
    simp_rw [← div_eq_inv_mul] at hu
    have ht := hu.const_mul 2
    rw [mul_zero] at ht
    refine ⟨R,A,ha,fun i => hb i R (hV i),
      squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ ht⟩
    intro i
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (he i) (Real.sqrt_nonneg _)

theorem represents_perturb {C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)}
    {Γ Γ' : J → ∀ i, unitaryGroup (X i) ℂ}
    (h : Represents l C Γ)
    (ha : ∀ j, Tendsto (fun i => HS.dist₂ (Γ' j i) (Γ j i)) l (𝓝 0)) :
    Represents l C Γ' := by
  intro S
  rw [h S]
  exact ⟨fun hc j => (hc j).replace_right (ha j), fun hc j =>
    (hc j).replace_right ((ha j).congr' (Eventually.of_forall fun _ => HS.invariant.symm _ _))⟩

theorem exact_represents [Countable G] (h : RelativeT.Property G ⊤) (s : J → G)
    (hs : Subgroup.closure (Set.range s) = ⊤)
    (ρ : ∀ i, G →* unitaryGroup (X i) ℂ)
    {Γ : J → ∀ i, unitaryGroup (X i) ℂ}
    (ha : ∀ j, Tendsto (fun i => HS.dist₂ (Γ j i) (ρ i (s j))) l (𝓝 0)) :
    Represents l (fun i => exactAlgebra (ρ i)) Γ :=
  represents_perturb ((exact_first h s hs ρ).represents fun i =>
    exactAlgebra_star (ρ i)) ha

end LinearTest.Internal
