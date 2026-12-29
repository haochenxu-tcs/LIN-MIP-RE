import LinearTest.NearRank

/-!
# General commutator-fixed recovery (P K.3 and E E.3)

A simple eigenvalue of an operator near a rank-one projection supplies an
invariant line, even for a nonnormal operator. This proves the pointwise
lemma without assuming that the commutators act as scalars on the whole
space. For measured central-character fields see FiberRecovery instead.
-/
noncomputable section
namespace LinearTest.CentralFiber
open scoped InnerProductSpace

variable {N E : Type*} [Group N] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An eigenspace above the error has dimension at most one. -/
theorem eigenline (u : E) (S : E →L[ℂ] E) {a : ℂ} (ha : ‖S - rank u‖ < ‖a‖)
    (x : E) (hx : ⟪u,x⟫_ℂ = 1) (he : S x = a • x)
    (y : E) (hy : S y = a • y) : y = ⟪u,y⟫_ℂ • x := by
  let z := y - ⟪u,y⟫_ℂ • x
  have hz : ⟪u,z⟫_ℂ = 0 := by
    simp only [z, inner_sub_right, inner_smul_right, hx, mul_one, sub_self]
  have hD : (S - rank u) z = a • z := by
    rw [ContinuousLinearMap.sub_apply,rank_apply,hz,zero_smul,sub_zero]
    unfold z
    rw [map_sub,map_smul,hy,he,smul_sub,smul_comm a]
  have h := (S - rank u).le_opNorm z
  rw [hD,norm_smul] at h
  by_contra hn
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

variable (R : N →* (E ≃ₗᵢ[ℂ] E))

/-- A unitary action on a common line is trivial on the derived subgroup. -/
theorem line_fixed (x : E) (h : ∀ g, ∃ c : ℂ, R g x = c • x) :
    ∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, R g x = x := by
  let B : Subgroup N := {
    carrier := {g | R g x = x}
    one_mem' := by simp
    mul_mem' := by
      intro g k hg hk
      change R g x = x at hg
      change R k x = x at hk
      change R (g*k) x = x
      rw [action_mul, hk, hg]
    inv_mem' := by
      intro g hg
      change R g x = x at hg
      change R g⁻¹ x = x
      rw [← hg, ← action_mul, inv_mul_cancel, map_one]
      exact hg.symm
  }
  change ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆ ≤ B
  refine Subgroup.commutator_le.mpr ?_
  intro g _ k _
  obtain ⟨c,hc⟩ := h g
  obtain ⟨d,hd⟩ := h k
  have he : R (g*k) x = R (k*g) x := by
    rw [action_mul,action_mul,hd,hc,map_smul,map_smul,hc,hd,smul_comm]
  have hcomm : g*k = ⁅g,k⁆ * (k*g) := by simp [commutatorElement_def,mul_assoc]
  rw [hcomm,action_mul R ⁅g,k⁆] at he
  obtain ⟨b,hb⟩ := h (k*g)
  change R ⁅g,k⁆ x = x
  by_cases hn : x = 0
  · simp [hn]
  have hb' : b ≠ 0 := by
    intro h₀
    rw [h₀, zero_smul] at hb
    exact hn ((R (k*g)).injective (hb.trans (map_zero _).symm))
  rw [hb,map_smul] at he
  exact smul_right_injective _ hb' he

variable [CompleteSpace E]

/-- Normalized case with the stronger operator-norm control. -/
theorem recover_unit (u : E) (hu : ‖u‖ = 1) (S : E →L[ℂ] E)
    (hs : ∀ g v, S (R g v) = R g (S v)) {d : ℝ} (hd : ‖S - rank u‖ ≤ d) :
    ∃ x, (∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, R g x = x) ∧ ‖x - u‖ ≤ 7*d := by
  by_cases hsmall : d < 1/7
  · obtain ⟨x,a,hx,he,ha,hb⟩ := near_eigenvector u hu S hd hsmall
    refine ⟨x, line_fixed R x ?_, hb⟩
    intro g
    refine ⟨_, eigenline u S (hd.trans_lt ha) x hx he (R g x) ?_⟩
    rw [hs,he,map_smul]
  · refine ⟨0, fun g _ => map_zero _, ?_⟩
    rw [zero_sub,norm_neg,hu]
    linarith

/-- The actual normalized-to-original step of K.4/E.4 for arbitrary
commuting operators. On nonzero fibers the unit vector is paired with
S divided by the norm of f. No scalar-character hypothesis is required. -/
theorem corrected_pointwise (f : E) (S : E →L[ℂ] E)
    (hs : ∀ g v, S (R g v) = R g (S v)) {d : ℝ} (hd : ‖S - field f‖ ≤ d) :
    ∃ y, (f = 0 → y = 0) ∧ (∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, R g y = y) ∧
      ‖y-f‖ ≤ 7*d := by
  by_cases hz : f = 0
  · have h := (norm_nonneg _).trans hd
    refine ⟨0,fun _ => rfl,fun g _ => map_zero _, ?_⟩
    rw [hz, sub_self, norm_zero]
    positivity
  have hr := norm_pos_iff.mpr hz
  have hu : ‖‖f‖⁻¹ • f‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  have hcom (g : N) (v : E) : (‖f‖⁻¹ • S) (R g v) = R g ((‖f‖⁻¹ • S) v) := by
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hs]
    simp only [← Complex.coe_smul,map_smul]
  obtain ⟨x,hx,hb⟩ := recover_unit R _ hu _ hcom (corrected_bound f S hd)
  refine ⟨‖f‖ • x,fun h => False.elim (hz h),?_,?_⟩
  · intro g hg
    rw [← Complex.coe_smul, map_smul, hx g hg]
  calc
    _ = ‖‖f‖ • (x - ‖f‖⁻¹ • f)‖ := by rw [smul_sub, smul_inv_smul₀ hr.ne']
    _ = ‖f‖ * ‖x - ‖f‖⁻¹ • f‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ ‖f‖ * (7 * (d / ‖f‖)) := mul_le_mul_of_nonneg_left hb hr.le
    _ = _ := by rw [mul_left_comm, mul_div_cancel₀ _ hr.ne']

/-- P K.3 and E E.3 with any finite upper bound for the HS error. -/
theorem commutator_fixed_bound (ξ : E) (S : E →L[ℂ] E)
    (hs : ∀ g v, S (R g v) = R g (S v)) {d : ℝ} (hd : IsHSBound (S - rank ξ) d) :
    ∃ η, (∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, R g η = η) ∧
      ‖η - ξ‖ * ‖ξ‖ ≤ 7*d := by
  have he : IsHSBound (‖ξ‖⁻¹ • S - field ξ) (‖ξ‖⁻¹ * d) := by
    rw [field, ← smul_sub]
    exact hd.scale (by positivity)
  have hcom (g : N) (v : E) : (‖ξ‖⁻¹ • S) (R g v) = R g ((‖ξ‖⁻¹ • S) v) := by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hs]
    simp only [← Complex.coe_smul,map_smul]
  obtain ⟨η,_,hη,hb⟩ := corrected_pointwise R ξ _ hcom he.opnorm
  refine ⟨η,hη,?_⟩
  by_cases hz : ξ = 0
  · rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (by norm_num) hd.1
  have hr := norm_pos_iff.mpr hz
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left hb hr.le).trans
  rw [mul_left_comm, mul_inv_cancel_left₀ hr.ne']

/-- P K.3 / E E.3 with a Hilbert–Schmidt input and the exact error.
The least-bound formulation is the graph of the unnormalized HS norm. -/
theorem commutator_fixed (ξ : E) (S : E →L[ℂ] E)
    (hs : ∀ g v, S (R g v) = R g (S v)) (hfin : ∃ c, IsHSBound S c) :
    ∃ (η : E) (d : ℝ), IsLeast {b | IsHSBound (S - rank ξ) b} d ∧
      (∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, R g η = η) ∧
      ‖η - ξ‖ * ‖ξ‖ ≤ 7*d := by
  obtain ⟨c,hc⟩ := hfin
  have h : IsHSBound (rank ξ) (‖ξ‖ * ‖ξ‖) := outer_bound ξ ξ
  have hl := (hc.sub h).least
  obtain ⟨η,hη,hb⟩ := commutator_fixed_bound R ξ S hs hl.1
  exact ⟨η,_,hl,hη,hb⟩

end LinearTest.CentralFiber
