import LinearTest.CentralFiber
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Hilbert–Schmidt estimates for the central-character argument

In arbitrary complex dimension a bound r on the Hilbert–Schmidt norm
means a bound r² on the sum of image squared norms for *every* finite
orthonormal family. This includes the zero-dimensional case. On operators
admitting a finite bound, a least such bound exists. All computations use
this unnormalized norm, as in P K.3–K.4 and E E.3–E.4.
-/

noncomputable section
namespace LinearTest.CentralFiber
open Finset
open scoped InnerProductSpace

variable {E F N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Group N]

/-- An upper bound on the unnormalized Hilbert–Schmidt norm. -/
def IsHSBound (S : E →L[ℂ] E) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ (n : ℕ) (e : Fin n → E), Orthonormal ℂ e → (∑ i, ‖S (e i)‖ ^ 2) ≤ δ^2

variable {S T : E →L[ℂ] E} {a b : ℝ}

theorem IsHSBound.opnorm (h : IsHSBound S a) : ‖S‖ ≤ a := by
  refine S.opNorm_le_bound h.1 ?_
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  let v := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hx'.ne']
  have hv' : Orthonormal ℂ (fun _ : Fin 1 => v) :=
    ⟨fun _ => hv, fun _ _ hij => False.elim (hij (Subsingleton.elim _ _))⟩
  have ht := h.2 _ _ hv'
  rw [Fintype.sum_unique] at ht
  have h₁ : ‖S v‖ ≤ a := (sq_le_sq₀ (norm_nonneg _) h.1).mp ht
  have h₂ : ‖x‖ • v = x := smul_inv_smul₀ hx'.ne' _
  calc
    _ = ‖S (‖x‖ • v)‖ := by rw [h₂]
    _ = ‖S v‖ * ‖x‖ := by
      rw [ContinuousLinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

theorem IsHSBound.mono (h : IsHSBound S a) (hab : a ≤ b) : IsHSBound S b :=
  ⟨h.1.trans hab, fun n e he => (h.2 n e he).trans (pow_le_pow_left₀ h.1 hab 2)⟩

/-- The least finite upper bound is attained whenever one exists. -/
theorem IsHSBound.least (h : IsHSBound S a) :
    IsLeast {r : ℝ | IsHSBound S r} (sInf {r : ℝ | IsHSBound S r}) := by
  let A := {r : ℝ | IsHSBound S r}
  have hn : A.Nonempty := ⟨a,h⟩
  have hz : 0 ≤ sInf A := le_csInf hn fun _ hr => hr.1
  refine ⟨⟨hz,?_⟩, fun _ hr => csInf_le (show BddBelow A from ⟨0, fun _ ht => ht.1⟩) hr⟩
  intro n e he
  have hb : Real.sqrt (∑ i, ‖S (e i)‖ ^ 2) ≤ sInf A := by
    refine le_csInf hn ?_
    intro r hr
    exact Real.sqrt_le_iff.mpr ⟨hr.1, hr.2 n e he⟩
  exact (Real.sqrt_le_iff.mp hb).2

theorem IsHSBound.add (hS : IsHSBound S a) (hT : IsHSBound T b) : IsHSBound (S + T) (a+b) := by
  refine ⟨add_nonneg hS.1 hT.1, ?_⟩
  intro n e he
  let f := fun i => ‖S (e i)‖
  let g := fun i => ‖T (e i)‖
  have h₁ : (∑ i, f i ^ 2) ≤ a ^ 2 := hS.2 _ _ he
  have h₂ : (∑ i, g i ^ 2) ≤ b ^ 2 := hT.2 _ _ he
  have h₃ : (∑ i, f i * g i) ≤ a * b := by
    apply (sq_le_sq₀ (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg hS.1 hT.1)).mp
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq univ f g).trans
      (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∑ i, (f i ^ 2 + 2 * (f i * g i) + g i ^ 2) := by
      apply sum_le_sum
      intro i _
      rw [ContinuousLinearMap.add_apply, ← mul_assoc, ← add_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      linarith only [h₁,h₂,h₃]

theorem IsHSBound.neg (h : IsHSBound S a) : IsHSBound (-S) a := by
  refine ⟨h.1, fun n e he => ?_⟩
  simpa only [ContinuousLinearMap.neg_apply, norm_neg] using h.2 n e he

theorem IsHSBound.sub (hS : IsHSBound S a) (hT : IsHSBound T b) : IsHSBound (S - T) (a+b) := by
  rw [sub_eq_add_neg]
  exact hS.add hT.neg

theorem IsHSBound.scale (h : IsHSBound S a) {r : ℝ} (hr : 0 ≤ r) :
    IsHSBound (r • S) (r*a) := by
  refine ⟨mul_nonneg hr h.1, fun n e he => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    mul_pow, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.2 n e he) (sq_nonneg _)

/-- Send v to ⟪x,v⟫ y. -/
def outer (x y : E) : E →L[ℂ] E := (innerSL ℂ x).smulRight y

theorem outer_bound (x y : E) : IsHSBound (outer x y) (‖x‖ * ‖y‖) := by
  refine ⟨by positivity, ?_⟩
  intro n e he
  simp only [outer, ContinuousLinearMap.smulRight_apply, innerSL_apply, norm_smul,
    norm_inner_symm (𝕜 := ℂ) x, mul_pow, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (he.sum_inner_products_le x) (sq_nonneg _)

theorem field_bound (x : E) : IsHSBound (field x) ‖x‖ := by
  have h : IsHSBound (rank x) (‖x‖ * ‖x‖) := outer_bound x x
  apply (h.scale (inv_nonneg.mpr (norm_nonneg x))).mono
  by_cases hx : x = 0
  · simp [hx]
  rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]

theorem norm_field_mul (x : E) : ‖x‖ • field x = rank x := by
  by_cases hx : x = 0
  · ext v
    simp [hx, rank_apply]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

theorem field_norm (x : E) : IsLeast {r : ℝ | IsHSBound (field x) r} ‖x‖ := by
  refine ⟨field_bound x, ?_⟩
  intro a ha
  change IsHSBound (field x) a at ha
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact ha.1
  have hr := norm_pos_iff.mpr hx
  have he : field x x = ‖x‖ • x := by
    rw [field, ContinuousLinearMap.smul_apply, rank_apply, inner_self_eq_norm_sq_to_K,
      sq, mul_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ), ← RCLike.real_smul_eq_coe_smul (K := ℂ), inv_smul_smul₀ hr.ne']
  have h := (field x).le_of_opNorm_le ha.opnorm x
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le] at h
  exact le_of_mul_le_mul_right h hr

theorem rank_difference (x y : E) :
    rank x - rank y = outer (x-y) x + outer y (x-y) := by
  ext v
  simp only [ContinuousLinearMap.sub_apply, rank_apply, ContinuousLinearMap.add_apply,
    outer, ContinuousLinearMap.smulRight_apply, innerSL_apply, inner_sub_left, sub_smul,
    smul_sub]
  abel

private theorem field_lipschitz_of_le (x y : E) (hy : ‖y‖ ≤ ‖x‖) :
    IsHSBound (field x - field y) (3 * ‖x-y‖) := by
  by_cases hx : x = 0
  · have hy' := norm_eq_zero.mp (le_antisymm (hy.trans_eq (by simp [hx])) (norm_nonneg _))
    rw [hx, hy', sub_self, sub_self, norm_zero, mul_zero]
    exact ⟨le_rfl, by simp⟩
  have hn := norm_pos_iff.mpr hx
  have hr : IsHSBound (rank x - rank y) (‖x-y‖ * ‖x‖ + ‖y‖ * ‖x-y‖) := by
    rw [rank_difference]
    exact (outer_bound (x-y) x).add (outer_bound y (x-y))
  have hdiff : ‖x‖ • (field x - field y) =
      (rank x - rank y) - (‖x‖ - ‖y‖) • field y := by
    rw [smul_sub, sub_smul, norm_field_mul, norm_field_mul]
    abel
  have hres : IsHSBound (‖x‖ • (field x - field y)) (‖x‖ * (3 * ‖x-y‖)) := by
    rw [hdiff]
    apply (hr.sub ((field_bound y).scale (sub_nonneg.mpr hy))).mono
    have h₁ := mul_le_mul_of_nonneg_right (norm_sub_norm_le x y) (norm_nonneg y)
    have h₂ := mul_le_mul_of_nonneg_right hy (norm_nonneg (x-y))
    linarith only [h₁, h₂]
  have h := hres.scale (inv_nonneg.mpr hn.le)
  rwa [inv_smul_smul₀ hn.ne', inv_mul_cancel_left₀ hn.ne'] at h

/-- Normalizing the larger vector first avoids a small denominator. -/
theorem field_lipschitz (x y : E) : IsHSBound (field x - field y) (3 * ‖x-y‖) := by
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact field_lipschitz_of_le x y h
  · have hh := (field_lipschitz_of_le y x h).neg
    rwa [neg_sub, norm_sub_rev y x] at hh

/-- Homogeneity for the nonnegative Radon–Nikodym factors. -/
theorem field_scale (x : E) {r : ℝ} (hr : 0 ≤ r) : field (r • x) = r • field x := by
  by_cases hr' : r = 0
  · ext v
    simp [hr', field, rank_apply]
  rw [field, field, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, rank_real,
    smul_smul, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hr', mul_comm]

/-- Equivariance under all unitary identifications of fibers. -/
theorem field_equivariant (U : E ≃ₗᵢ[ℂ] F) (x v : E) :
    field (U x) (U v) = U (field x v) := by
  rw [field, field, U.norm_map, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    rank_apply, U.inner_map_map, rank_apply]
  simp only [← Complex.coe_smul, map_smul]

/-- Combining equivariance and the Lipschitz bound controls the translated
field at the scale of the translated vector. -/
theorem field_transport (U : E ≃ₗᵢ[ℂ] F) (x : E) (y : F) {r : ℝ} (hr : 0 ≤ r) :
    (∀ v, (r • field (U x)) (U v) = r • U (field x v)) ∧
    IsHSBound (r • field (U x) - field y) (3 * ‖r • U x - y‖) := by
  constructor
  · intro v
    rw [ContinuousLinearMap.smul_apply, field_equivariant]
  · rw [← field_scale _ hr]
    exact field_lipschitz _ _

theorem recover_hs (R : N →* (E ≃ₗᵢ[ℂ] E))
    (hc : ∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, ∃ z : ℂ, ∀ x, R g x = z • x)
    (f : E) (S : E →L[ℂ] E) (hs : ∀ g x, S (R g x) = R g (S x))
    {δ : ℝ} (hd : IsHSBound (S - field f) δ) :
    (∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, R g (recover f δ) = recover f δ) ∧
    ‖recover f δ - f‖ ≤ 7 * δ :=
  recover_spec R hc f S hs hd.opnorm

end LinearTest.CentralFiber
