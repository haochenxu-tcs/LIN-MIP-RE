import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The spectral step of (H1) in P Theorem 4.2

The link estimate gives a quadratic inequality for the walk M. Put D = 1 - M
and c = 1 - γ/(1-γ). Then ‖D x‖² ≥ c ⟪x,D x⟫. Apply positivity of D at
c x - D x to deduce the gap on range D, then use density in the orthogonal
complement of the fixed vectors. This works on the full real Hilbert space,
even when M has continuous spectrum.
-/

namespace LinearTest.ChamberSpectral
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (M : E →L[ℝ] E)
    (hs : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ)
    (hc : ∀ x, ⟪x, M x⟫_ℝ ≤ ‖x‖^2)
    {γ : ℝ}
    (hγ0 : 0 ≤ γ)
    (hγ : γ < 1/2)
    (hl : ∀ x, ⟪x, M x⟫_ℝ ≤ γ * ‖x‖^2 + (1-γ) * ‖M x‖^2)

include hs hc hγ hl

theorem gap_on_range (x : E) :
    ⟪x - M x, M (x - M x)⟫_ℝ ≤ γ / (1-γ) * ‖x - M x‖^2 := by
  let D : E →L[ℝ] E := 1 - M
  let c := 1 - γ / (1-γ)
  have he (z : E) : D z = z - M z := rfl
  have hden : 0 < 1 - γ := by linarith
  have hpos : 0 < c := sub_pos.mpr ((div_lt_one hden).mpr (by linarith))
  have hD (z : E) : 0 ≤ ⟪z, D z⟫_ℝ := by
    rw [he, inner_sub_right, real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (hc z)
  have hsym (u v : E) : ⟪u, D v⟫_ℝ = ⟪D u, v⟫_ℝ := by
    rw [he, he, inner_sub_left, inner_sub_right, hs]
  have hx : c * ⟪x, D x⟫_ℝ ≤ ‖D x‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hden
    rw [← mul_assoc, show (1-γ) * c = 1-2*γ by
      unfold c
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hden.ne']
      ring]
    rw [he, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    linarith only [hl x]
  have hmain : c * ‖D x‖ ^ 2 ≤ ⟪D x, D (D x)⟫_ℝ := by
    have h := hD (c • x - D x)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hsym x (D x), real_inner_self_eq_norm_sq] at h
    linarith only [h, mul_le_mul_of_nonneg_left hx hpos.le]
  rw [he (D x), inner_sub_right, real_inner_self_eq_norm_sq] at hmain
  change ⟪D x, M (D x)⟫_ℝ ≤ γ / (1-γ) * ‖D x‖^2
  unfold c at hmain
  linarith only [hmain]

variable [CompleteSpace E]

/-- The upper bound away from fixed vectors follows from the link inequality. -/
theorem gap (x : E) (hx : ∀ y, M y = y → ⟪x,y⟫_ℝ = 0) :
    ⟪x, M x⟫_ℝ ≤ γ / (1-γ) * ‖x‖^2 := by
  let K : Submodule ℝ E := LinearMap.range (1 - M : E →L[ℝ] E)
  have hxK : x ∈ closure (K : Set E) := by
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
    apply (Kᗮ.mem_orthogonal' _).mpr
    intro y hy
    apply hx
    have hz (z : E) : ⟪z, y - M y⟫_ℝ = 0 := by
      have h := (K.mem_orthogonal _).mp hy (z - M z) ⟨z, rfl⟩
      rwa [inner_sub_left, hs, ← inner_sub_right] at h
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp (hz (y-M y)))).symm
  let T := {z : E | ⟪z, M z⟫_ℝ ≤ γ / (1-γ) * ‖z‖^2}
  have hT : IsClosed T :=
    isClosed_le (continuous_id.inner M.continuous)
      (continuous_const.mul (continuous_id.norm.pow 2))
  apply closure_minimal _ hT hxK
  rintro _ ⟨y,rfl⟩
  exact gap_on_range M hs hc hγ hl y

include hγ0 in
/-- (H1) in terms of the bound on pairings with fixed vectors. -/
theorem h1 (x : E) {a : ℝ}
    (hfix : ∀ y, M y = y → ⟪x,y⟫_ℝ ≤ a * ‖y‖) :
    ⟪x, M x⟫_ℝ ≤ a^2 + γ / (1-γ) * ‖x‖^2 := by
  let K : Submodule ℝ E := LinearMap.ker (1 - M : E →L[ℝ] E)
  haveI : CompleteSpace K :=
    (ContinuousLinearMap.isClosed_ker (1 - M : E →L[ℝ] E)).completeSpace_coe
  have hK (z : E) : z ∈ K ↔ M z = z := by
    change z - M z = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  let y : E := K.orthogonalProjection x
  have hy : M y = y := (hK y).mp (K.orthogonalProjection x).property
  have ho (z : E) (hz : M z = z) : ⟪x - y,z⟫_ℝ = 0 :=
    Submodule.orthogonalProjection_inner_eq_zero x z ((hK z).mpr hz)
  have hxy : ⟪x, y⟫_ℝ = ‖y‖^2 := by
    have h := ho y hy
    rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h
  have hya : ‖y‖^2 ≤ a^2 := by
    have h := hfix y hy
    rw [hxy] at h
    linarith only [h, sq_nonneg (a - ‖y‖)]
  have hn : ‖x-y‖^2 ≤ ‖x‖^2 := by
    rw [norm_sub_sq_real, hxy]
    linarith only [sq_nonneg ‖y‖]
  have hw : ⟪y, M x⟫_ℝ = ‖y‖^2 := by rw [← hs, hy, real_inner_comm, hxy]
  have hg := (gap M hs hc hγ hl (x - y) ho).trans
    (mul_le_mul_of_nonneg_left hn (div_nonneg hγ0 (by linarith)))
  rw [map_sub, hy, inner_sub_left, inner_sub_right, inner_sub_right, hxy, hw,
    real_inner_self_eq_norm_sq] at hg
  linarith only [hg, hya]

end LinearTest.ChamberSpectral
