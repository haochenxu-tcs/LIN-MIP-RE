import Recovery.TAnalytic

/-! # Finding almost perpendicular links between two closed subspaces

If the intersection is zero and the angle is zero, normalized differences
of pairs of vectors in the subspaces can have arbitrarily small projections
on both sides. This proof uses duality on a dense linear range. -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open Filter RelativeT
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Space (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Submodule ℂ E

def proj (U : Space E) [U.HasOrthogonalProjection] : E →L[ℂ] E :=
  U.subtypeL.comp U.orthogonalProjection

variable (U V : Space E) [CompleteSpace U] [CompleteSpace V]

theorem proj_mem (x : E) : proj U x ∈ U := (U.orthogonalProjection x).property

theorem proj_self {x : E} (hx : x ∈ U) : proj U x = x :=
  congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self (⟨x,hx⟩ : U))

theorem proj_contract (x : E) : ‖proj U x‖ ≤ ‖x‖ :=
  (U.orthogonalProjection.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) U.orthogonalProjection_norm_le)

theorem proj_minimal (x : E) {y : E} (hy : y ∈ U) :
    ‖x - proj U x‖ ≤ ‖x-y‖ := by
  change ‖x - (U.orthogonalProjection x : E)‖ ≤ _
  rw [Submodule.orthogonalProjection_minimal]
  exact ciInf_le (show BddBelow (Set.range (fun v : U => ‖x - v.val‖)) from
    ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) (⟨y,hy⟩ : U)

theorem proj_pair (x : E) {y : E} (hy : y ∈ U) :
    ⟪proj U x,y⟫_ℂ = ⟪x,y⟫_ℂ :=
  Submodule.inner_orthogonalProjection_eq_of_mem_right U (⟨y,hy⟩ : U) x

theorem proj_symm (x y : E) : ⟪proj U x,y⟫_ℂ = ⟪x,proj U y⟫_ℂ :=
  Submodule.inner_orthogonalProjection_left_eq_right U x y

theorem proj_perp (x : E) {y : E} (hy : y ∈ U) :
    ⟪x-proj U x,y⟫_ℂ = 0 := by rw [inner_sub_left,proj_pair _ _ hy,sub_self]

theorem proj_norm_sq (x : E) : ‖proj U x‖^2 + ‖x-proj U x‖^2 = ‖x‖^2 := by
  rw [add_comm,pow_two,pow_two,pow_two]
  exact (U.orthogonalProjectionFn_norm_sq x).symm

theorem proj_angle (x y : E) :
    ⟪x-proj U x,y⟫_ℂ = ⟪x-proj U x,y-proj U y⟫_ℂ := by
  rw [inner_sub_right,proj_perp _ _ (proj_mem _ _),sub_zero]

def defect : U →ₗ[ℂ] U :=
  U.orthogonalProjection.toLinearMap.comp
    ((LinearMap.id - (proj V).toLinearMap).comp U.subtype)

theorem defect_pair (x y : U) :
    ⟪defect U V x,y⟫_ℂ = ⟪x.val-proj V x.val,y.val-proj V y.val⟫_ℂ :=
  (proj_pair U _ y.property).trans (proj_angle V _ _)

theorem dual (h : ∀ x, x ∈ U → x ∈ V → x = (0:E)) (C : ℝ)
    (hc : ∀ x : U, ‖x.val-proj V x.val‖ ≤ C * ‖defect U V x‖) (x : U) :
    ‖x.val‖ ≤ C * ‖x.val-proj V x.val‖ := by
  have hd : x ∈ closure (LinearMap.range (defect U V) : Set U) := by
    change x ∈ (LinearMap.range (defect U V)).topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
    intro z hz
    have h0 := (Submodule.mem_orthogonal _ _).mp hz _ ⟨z,rfl⟩
    change ⟪defect U V z,z⟫_ℂ = 0 at h0
    rw [defect_pair,inner_self_eq_zero,sub_eq_zero] at h0
    have hzv : z.val ∈ V := h0.symm ▸ proj_mem _ _
    rw [show z = 0 from Subtype.ext (h _ z.property hzv),inner_zero_right]
  have hy : ‖⟪x,x⟫_ℂ‖ ≤ C * ‖x‖ * ‖x.val-proj V x.val‖ := by
    refine closure_minimal (t := {w : U | ‖⟪w,x⟫_ℂ‖ ≤ C * ‖w‖ * ‖x.val-proj V x.val‖})
      ?_ (isClosed_le (by fun_prop) (by fun_prop)) hd
    rintro _ ⟨y,rfl⟩
    change ‖⟪defect U V y,x⟫_ℂ‖ ≤ _
    rw [defect_pair]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hc y) (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hy
  by_cases hx : x = 0
  · simp [hx]
  change ‖x‖ ≤ _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  linarith only [hy]

theorem pair (h : ∀ x, x ∈ U → x ∈ V → x = (0:E))
    (hgap : ∀ C : ℝ, ∃ x : U, C * ‖x.val-proj V x.val‖ < ‖x.val‖)
    (ε : ℝ) (he : 0 < ε) :
    ∃ y z : E, y ∈ U ∧ z ∈ V ∧ ‖y-z‖ = 1 ∧
      ‖proj U (y-z)‖ ≤ ε ∧ ‖proj V (y-z)‖ ≤ ε := by
  have hx : ∃ x : U, ε⁻¹ * ‖defect U V x‖ < ‖x.val-proj V x.val‖ := by
    by_contra! hn
    obtain ⟨x,hx⟩ := hgap (ε⁻¹)
    exact not_lt_of_ge (dual U V h _ hn x) hx
  obtain ⟨x,hx⟩ := hx
  let t := ‖x.val-proj V x.val‖
  have ht : 0 < t := (mul_nonneg (inv_nonneg.mpr he.le) (norm_nonneg _)).trans_lt hx
  let a : ℂ := (t:ℂ)⁻¹
  have ha : ‖a‖ = t⁻¹ := by
    unfold a
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg ht.le]
  refine ⟨a • x.val,a • proj V x.val,U.smul_mem _ x.property,
    V.smul_mem _ (proj_mem _ _),?_,?_,?_⟩
  · rw [← smul_sub,norm_smul,ha]
    exact inv_mul_cancel₀ ht.ne'
  · rw [← smul_sub,map_smul,norm_smul,ha,inv_mul_le_iff₀ ht,mul_comm]
    exact ((inv_mul_lt_iff₀ he).mp hx).le
  · rw [← smul_sub,map_smul,map_sub,proj_self V (proj_mem _ _),sub_self,smul_zero,norm_zero]
    exact he.le

end LinearTest.Kazhdan.Upgrade
