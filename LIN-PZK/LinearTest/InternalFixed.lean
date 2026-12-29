import LinearTest.InternalBounded

/-! # The fixed space equals the L² closure of the relative commutant

A projection of a bounded vector retains its operator bound. We obtain
this by Hilbert space minimization and diagonal lifting, without spectral
theory for unbounded affiliated operators.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Center Filter UniformSpace
open scoped Matrix Topology InnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {G : Type} [Group G]

section Abstract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* (E ≃ₗᵢ[ℂ] E))

theorem project_mem (v : E) (K : Set E) (hc : IsClosed K) (hk : Convex ℝ K)
    (ha : ∀ g, π g v ∈ K) : project π v ∈ K := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let S := {x : E | ∃ g, π g v = x}
  let H := closure (convexHull ℝ S)
  have hs (g : G) : π g v ∈ H :=
    subset_closure (subset_convexHull ℝ S ⟨g,rfl⟩)
  have hcl : IsClosed H := isClosed_closure
  have hco : Convex ℝ H := (convex_convexHull ℝ S).closure
  have hmin (K : Set E) (hc : IsClosed K) (hk : Convex ℝ K)
      (ha : ∀ g, π g v ∈ K) : H ⊆ K :=
    closure_minimal (convexHull_min (by rintro _ ⟨g,rfl⟩; exact ha g) hk) hc
  obtain ⟨w,hw,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_,hs 1⟩ hcl.isComplete hco 0
  simp only [zero_sub,norm_neg] at he
  have hwmin (x : E) (hx : x ∈ H) : ‖w‖ ≤ ‖x‖ := by
    rw [he]
    have hb : BddBelow (Set.range (fun z : H => ‖z.val‖)) :=
      ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hb (⟨x,hx⟩ : H)
  have hfix : w ∈ RelativeT.fixed π ⊤ := by
    intro g _
    have hgw : π g w ∈ H := by
      refine hmin ((π g) ⁻¹' H) (hcl.preimage (π g).continuous)
        (hco.linear_preimage (π g).toLinearEquiv.toLinearMap) ?_ hw
      intro h
      have hm := hs (g*h)
      rw [map_mul] at hm
      exact hm
    have hhalf := hwmin _ (hco.midpoint_mem hgw hw)
    rw [midpoint_eq_smul_add, norm_smul, invOf_eq_inv, norm_inv, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2)] at hhalf
    have hp := parallelogram_law_with_norm ℝ (π g w) w
    rw [(π g).norm_map] at hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith only [hp, pow_le_pow_left₀ (norm_nonneg _) hhalf 2, norm_nonneg (π g w - w)]))
  have heq : project π w = project π v := by
    refine hmin ((project π) ⁻¹' {project π v})
      (isClosed_singleton.preimage (project π).continuous)
      ((convex_singleton (project π v) : Convex ℝ ({project π v} : Set E)).linear_preimage (project π).toLinearMap) ?_ hw
    exact fun g => project_action π g v
  rw [← heq,project_self π hfix]
  exact hmin K hc hk ha hw

end Abstract

variable {U : Ultrafilter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {ρ : G → ∀ i, unitaryGroup (X i) ℂ} (hρ : Multiplicative U ρ)

theorem project_bounded (hu : (U : Filter ℕ) ≤ atTop) (A : Seq U X) {R : ℝ}
    (ha : ∀ i, OpBound (A.val i) R) :
    ∃ B : Seq U X, (∀ i, OpBound (B.val i) R) ∧
      (B : Space U X) = project (action hρ) (A : Space U X) := by
  refine project_mem (action hρ) (A : Space U X) (hasBound U X R)
    (hasBound_closed hu R) (hasBound_convex R) ?_
  intro g
  exact ⟨conjSeq (ρ g) A, fun i => opBound_act _ (ha i), (action_coe hρ g A).symm⟩

variable {J : Type} {s : J → G}

def commutant (U : Ultrafilter ℕ) (u : J → ∀ i, unitaryGroup (X i) ℂ) :
    Set (Space U X) :=
  {x | ∃ A : Seq U X, (A : Space U X) = x ∧ ∀ j,
    Tendsto (fun i => ‖(u j i).val * A.val i - A.val i * (u j i).val‖ /
      Real.sqrt (Fintype.card (X i) : ℝ)) (U : Filter ℕ) (𝓝 0)}

theorem fixed_eq_closure (hu : (U : Filter ℕ) ≤ atTop)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    (RelativeT.fixed (action hρ) ⊤ : Set (Space U X)) =
      closure (commutant U (ρ ∘ s)) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hd : DenseRange (fun a : Seq U X => (a : Space U X)) := Completion.denseRange_coe
    have hsubset : project (action hρ) '' Set.range (fun a : Seq U X => (a : Space U X))
        ⊆ commutant U (ρ ∘ s) := by
      rintro _ ⟨_,⟨A,rfl⟩,rfl⟩
      obtain ⟨R,_,ha⟩ := A.property
      obtain ⟨B,_,he⟩ := project_bounded hρ hu A ha
      exact ⟨B,he,(fixed_iff hρ hs B).mp (he.symm ▸ project_fixed (action hρ) _)⟩
    have hproj : x ∈ Set.range (project (action hρ)) :=
      ⟨x,project_self (action hρ) hx⟩
    exact closure_mono hsubset
      ((project (action hρ)).continuous.range_subset_closure_image_dense hd hproj)
  · refine closure_minimal ?_ (RelativeT.fixed_closed (action hρ) ⊤)
    rintro _ ⟨A,rfl,h⟩
    exact (fixed_iff hρ hs A).mpr h

end LinearTest.Internal
