import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commutator-fixed recovery on central-character fibers

On these fibers the commutator subgroup acts by scalars. This permits a direct
substitute for the spectral selection in P K.4 and E E.4. If the normalized
rank-one operator is close to the commutant, each translate of the vector
is nearly a scalar multiple. Hence every elementary commutator scalar, and
all its powers, lie close enough to one that the scalar must equal one.
The resulting selection uses only a norm threshold, in arbitrary dimension.
-/

noncomputable section

namespace LinearTest.CentralFiber
open scoped InnerProductSpace

/-- The unit circle has no nontrivial cyclic subgroup inside this ball. -/
theorem powers_near_one (z : ℂ) (hz : ‖z‖ = 1)
    (h : ∀ n : ℕ, ‖z ^ n - 1‖ ≤ 8 / 7) : z = 1 := by
  let A := Set.range (fun n : ℕ => ‖z ^ n - 1‖)
  have ha : A.Nonempty := ⟨_, 0, rfl⟩
  have hb : BddAbove A := by
    refine ⟨8 / 7, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact h n
  have hs (n : ℕ) : ‖z^n - 1‖ ≤ sSup A := le_csSup hb ⟨n, rfl⟩
  have hu : sSup A ≤ 2 / 3 * sSup A := by
    refine csSup_le ha ?_
    rintro _ ⟨n, rfl⟩
    have hn : ‖z^n‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hpar := parallelogram_law_with_norm ℂ (z^n) (1:ℂ)
    rw [hn, norm_one] at hpar
    have hk : 3 / 2 ≤ ‖z^n + 1‖ := by
      nlinarith [sq_nonneg (‖z^n + 1‖ - 3/2), h n, norm_nonneg (z^n - 1),
        norm_nonneg (z^n + 1)]
    have h2 := hs (n+n)
    rw [pow_add, show z^n * z^n - 1 = (z^n - 1) * (z^n + 1) by ring, norm_mul] at h2
    linarith only [h2, mul_le_mul_of_nonneg_left hk (norm_nonneg (z^n - 1))]
  have h1 := hs 1
  rw [pow_one] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [h1, hu]) (norm_nonneg _)))

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Group N]

/-- The operator x ↦ ⟪f,x⟫ f. -/
def rank (f : E) : E →L[ℂ] E := (innerSL ℂ f).smulRight f

/-- The homogeneous rank-one field, naturally zero at zero. -/
def field (f : E) : E →L[ℂ] E := ‖f‖⁻¹ • rank f

/-- The selected vector, using any upper bound δ on operator-norm error. -/
def recover (f : E) (δ : ℝ) := if 7 * δ < ‖f‖ then f else 0

theorem rank_apply (u x : E) : rank u x = ⟪u,x⟫_ℂ • u := rfl

theorem rank_unit {u : E} (hu : ‖u‖ = 1) : rank u u = u := by
  rw [rank_apply, inner_self_eq_norm_sq_to_K, hu]
  simp

theorem rank_real (r : ℝ) (u : E) : rank (r • u) = (r * r) • rank u := by
  ext x
  simp only [rank_apply, ContinuousLinearMap.smul_apply, inner_smul_left_eq_smul]
  rw [smul_assoc, ← smul_smul, smul_comm (⟪u,x⟫_ℂ) r]

theorem corrected_bound (f : E) (S : E →L[ℂ] E) {δ : ℝ} (hd : ‖S - field f‖ ≤ δ) :
    ‖‖f‖⁻¹ • S - rank (‖f‖⁻¹ • f)‖ ≤ δ / ‖f‖ := by
  rw [rank_real, ← smul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (norm_nonneg _))

variable (R : N →* (E ≃ₗᵢ[ℂ] E))

theorem action_mul (g h : N) (x : E) : R (g*h) x = R g (R h x) := by
  rw [map_mul]
  rfl

theorem translate (u : E) (hu : ‖u‖ = 1) (S : E →L[ℂ] E)
    (hs : ∀ g x, S (R g x) = R g (S x)) {d : ℝ} (hd : ‖S - rank u‖ ≤ d) (g : N) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ‖R g u - c • u‖ ≤ 2 * d := by
  have he (v : E) (hv : ‖v‖ = 1) : ‖S v - rank u v‖ ≤ d := by
    have h := (S - rank u).le_opNorm v
    rw [ContinuousLinearMap.sub_apply, hv, mul_one] at h
    exact h.trans hd
  refine ⟨⟪u, R g u⟫_ℂ, ?_, ?_⟩
  · simpa only [hu, (R g).norm_map, mul_one] using norm_inner_le_norm (𝕜 := ℂ) u (R g u)
  · rw [← rank_apply]
    have h₁ := he u hu
    rw [rank_unit hu] at h₁
    have h₂ : ‖R g u - S (R g u)‖ ≤ d := by
      rw [hs, ← map_sub, (R g).norm_map, norm_sub_rev]
      exact h₁
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (S (R g u)) _).trans
      (add_le_add h₂ (he _ ((R g).norm_map u |>.trans hu)))

private theorem two_moves (u : E) (g h : N) (a b : ℂ) {d : ℝ}
    (hb : ‖b‖ ≤ 1) (hg : ‖R g u - a • u‖ ≤ 2 * d) (hh : ‖R h u - b • u‖ ≤ 2 * d) :
    ‖R g (R h u) - (b * a) • u‖ ≤ 4 * d := by
  have h₁ : ‖R g (R h u) - b • R g u‖ ≤ 2 * d := by
    rw [← map_smul, ← map_sub, (R g).norm_map]
    exact hh
  have h₂ : ‖b • R g u - (b * a) • u‖ ≤ 2 * d := by
    rw [mul_smul, ← smul_sub, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hg
  apply (norm_sub_le_norm_sub_add_norm_sub _ (b • R g u) _).trans
  linarith only [h₁, h₂]

theorem swap_estimate (u : E) (hu : ‖u‖ = 1) (S : E →L[ℂ] E)
    (hs : ∀ g x, S (R g x) = R g (S x)) {d : ℝ} (hd : ‖S - rank u‖ ≤ d) (g h : N) :
    ‖R g (R h u) - R h (R g u)‖ ≤ 8 * d := by
  obtain ⟨a, ha, hg⟩ := translate R u hu S hs hd g
  obtain ⟨b, hb, hh⟩ := translate R u hu S hs hd h
  have h₁ := two_moves R u g h a b hb hg hh
  have h₂ := two_moves R u h g b a ha hh hg
  rw [mul_comm a b, norm_sub_rev] at h₂
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((b*a) • u) _).trans
  linarith only [h₁,h₂]

/-- If one elementary commutator acts by z, the commutation
factor for the nth power of the first group element is z^n. -/
theorem swap_scalar_pow (g h : N) (z : ℂ) (hz : ∀ x, R ⁅g,h⁆ x = z • x)
    (n : ℕ) (x : E) :
    R (g^n) (R h x) = z^n • R h (R (g^n) x) := by
  have he : ⁅g,h⁆ * (h*g) = g*h := by simp [commutatorElement_def, mul_assoc]
  have he' (y : E) : R g (R h y) = z • R h (R g y) := by
    rw [← action_mul, ← he, action_mul, hz, action_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' g, action_mul, ih, map_smul, he', ← mul_smul, ← pow_succ, action_mul]

theorem commutator_trivial (u : E) (hu : ‖u‖ = 1) (S : E →L[ℂ] E)
    (hs : ∀ g x, S (R g x) = R g (S x))
    (hd : ‖S - rank u‖ ≤ 1 / 7)
    (hc : ∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, ∃ z : ℂ, ∀ x, R g x = z • x) :
    ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆ ≤ R.ker := by
  refine Subgroup.commutator_le.mpr ?_
  intro g hg h hh
  obtain ⟨z,hz⟩ := hc ⁅g,h⁆ (Subgroup.commutator_mem_commutator hg hh)
  have hzn : ‖z‖ = 1 := by
    have h₁ := congrArg norm (hz u)
    rwa [(R _).norm_map, norm_smul, hu, mul_one, eq_comm] at h₁
  have h₀ : z = 1 := by
    refine powers_near_one z hzn ?_
    intro n
    have hk := swap_estimate R u hu S hs hd (g^n) h
    rw [swap_scalar_pow R g h z hz] at hk
    have hsub (y : E) : z^n • y - y = (z^n - 1) • y := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, (R _).norm_map, (R _).norm_map, hu, mul_one] at hk
    linarith only [hk]
  rw [MonoidHom.mem_ker]
  ext x
  rw [hz, h₀, one_smul]
  rfl

/-- This threshold needs no choice of spectral projections. On every
central-character fiber it gives an actual fixed vector with factor 7,
including f = 0. Any upper bound on the operator norm is allowed. -/
theorem recover_spec
    (hc : ∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, ∃ z : ℂ, ∀ x, R g x = z • x)
    (f : E) (S : E →L[ℂ] E) (hs : ∀ g x, S (R g x) = R g (S x))
    {δ : ℝ} (hd : ‖S - field f‖ ≤ δ) :
    (∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, R g (recover f δ) = recover f δ) ∧
    ‖recover f δ - f‖ ≤ 7 * δ := by
  have hδ := (norm_nonneg _).trans hd
  unfold recover
  split
  · rename_i he
    have hn : 0 < ‖f‖ := by linarith only [hδ, he]
    have hunit : ‖‖f‖⁻¹ • f‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
    have hcom (g : N) (x : E) : (‖f‖⁻¹ • S) (R g x) = R g ((‖f‖⁻¹ • S) x) := by
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hs]
      simp only [← Complex.coe_smul, map_smul]
    have hu : δ / ‖f‖ ≤ 1 / 7 := (div_le_iff₀ hn).mpr (by linarith only [he])
    have hc' := commutator_trivial R _ hunit _ hcom ((corrected_bound _ _ hd).trans hu) hc
    refine ⟨fun g hg => ?_, ?_⟩
    · rw [MonoidHom.mem_ker.mp (hc' hg)]
      rfl
    · rw [sub_self, norm_zero]
      positivity
  · rename_i he
    refine ⟨fun g _ => map_zero _, ?_⟩
    rw [zero_sub, norm_neg]
    exact le_of_not_gt he

end LinearTest.CentralFiber
