import LinearTest.FiberRecovery
import LinearTest.QuotientT

/-!
# The relative (T) argument after spectral disintegration (P K.4, E E.4)

This is a theorem about a supplied pair of direct-integral realizations.
Their existence for an arbitrary representation is a separate, open task.
The inputs below specify their metrics, measurable coordinates and actions.
Neither an invariant approximant nor a fixed-vector conclusion is an input.
-/

noncomputable section
namespace LinearTest.Decomposed
open MeasureTheory Filter CentralFiber FiberRecovery RelativeT
open scoped Topology InnerProductSpace

variable {X Γ H K : Type} [MeasurableSpace X] [Group Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]

/-- Measurable sections in the vector realization. Section representatives
are allowed to disagree on null sets. Norms are taken in the original H. -/
structure Vectors (μ : Measure X) (b : ∀ x, ℕ → E x) (H : Type)
    [NormedAddCommGroup H] where
  val : H → ∀ x, E x
  obs : ∀ u, Observable b (val u)
  sq : ∀ u, Integrable (fun x => ‖val u x‖^2) μ
  metric : ∀ u v, Integrable (fun x => ‖val u x - val v x‖^2) μ ∧
    (∫ x, ‖val u x - val v x‖^2 ∂μ) = ‖u-v‖^2
  full : ∀ f, Observable b f → Integrable (fun x => ‖f x‖^2) μ →
    ∃ u, ∀ᵐ x ∂μ, val u x = f x

/-- A Hilbert space of square-integrable Hilbert–Schmidt operator fields.
In the metric formula the least finite-family bound is the HS norm. -/
structure Operators (μ : Measure X) (b : ∀ x, ℕ → E x) (K : Type)
    [NormedAddCommGroup K] where
  val : K → ∀ x, E x →L[ℂ] E x
  metric : ∀ u v, ∃ d : X → ℝ, Measurable d ∧ Integrable (fun x => d x ^2) μ ∧
    (∫ x, d x ^2 ∂μ) = ‖u-v‖^2 ∧
    ∀ᵐ x ∂μ, IsLeast {r | IsHSBound (val u x - val v x) r} (d x)
  full : ∀ S : ∀ x, E x →L[ℂ] E x,
    (∀ i j, Measurable fun x => ⟪b x i, S x (b x j)⟫_ℂ) →
    ∀ d : X → ℝ, Measurable d → Integrable (fun x => d x ^2) μ →
      (∀ x, IsLeast {r | IsHSBound (S x) r} (d x)) →
      ∃ w, ∀ᵐ x ∂μ, val w x = S x

variable {μ : Measure X} {b : ∀ x, ℕ → E x}
    {N : Subgroup Γ} {π : Γ →* (H ≃ₗᵢ[ℂ] H)} {σ : Γ →* (K ≃ₗᵢ[ℂ] K)}

omit [InnerProductSpace ℂ H] in
theorem Vectors.ext_ae (V : Vectors μ b H) {u v : H}
    (h : ∀ᵐ x ∂μ, V.val u x = V.val v x) : u = v := by
  have he : ‖u-v‖^2 = 0 := by
    rw [← (V.metric u v).2]
    exact (integral_congr_ae (g := fun _ => (0:ℝ)) (by
      filter_upwards [h] with x hx
      simp [hx])).trans (integral_zero _ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

omit [InnerProductSpace ℂ K] in
theorem Operators.ext_ae (W : Operators μ b K) {u v : K}
    (h : ∀ᵐ x ∂μ, W.val u x = W.val v x) : u = v := by
  obtain ⟨d,_,_,he,hd⟩ := W.metric u v
  have hz : ‖u-v‖^2 = 0 := by
    rw [← he]
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [h,hd] with x hx hdx
    rw [hx,sub_self] at hdx
    have h₀ : IsHSBound (0 : E x →L[ℂ] E x) 0 :=
      ⟨le_rfl, by intros; simp⟩
    have eq := le_antisymm (hdx.2 h₀) hdx.1.1
    simp [eq]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

omit [InnerProductSpace ℂ H] [InnerProductSpace ℂ K] in
/-- Realize the homogeneous rank-one field using its coefficients, including
zero fibers. No measurable choice of a phase or eigenvector is involved. -/
theorem rank_section (V : Vectors μ b H) (W : Operators μ b K) (u : H) :
    ∃ w, ∀ᵐ x ∂μ, W.val w x = field (V.val u x) := by
  apply W.full (fun x => field (V.val u x)) _ (fun x => ‖V.val u x‖)
    (V.obs u).1 (V.sq u) (fun _ => field_norm _)
  intro i j
  have hj : Measurable (fun x => ⟪V.val u x, b x j⟫_ℂ) := by
    have h := Complex.continuous_conj.measurable.comp ((V.obs u).2 j)
    simpa only [Function.comp_def, inner_conj_symm] using h
  simp only [field, ContinuousLinearMap.smul_apply, rank_apply, ← Complex.coe_smul,
    inner_smul_right]
  exact (Complex.continuous_ofReal.measurable.comp (V.obs u).1.inv).mul
    (hj.mul ((V.obs u).2 i))

/-- Coordinate formulas of the vector and conjugate-tensor actions.
On N the base is stationary. On the ambient group both actions use the same
nonnegative Radon–Nikodym factor and the same nonsingular base change. -/
structure Actions (N : Subgroup Γ) (π : Γ →* (H ≃ₗᵢ[ℂ] H))
    (σ : Γ →* (K ≃ₗᵢ[ℂ] K)) (V : Vectors μ b H) (W : Operators μ b K) where
  R : ∀ x, N →* (E x ≃ₗᵢ[ℂ] E x)
  scalar : ∀ g ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆,
    ∀ᵐ x ∂μ, ∃ z : ℂ, ∀ v, R x g v = z • v
  vecN : ∀ (g : N) u, ∀ᵐ x ∂μ, V.val (π g u) x = R x g (V.val u x)
  opN : ∀ (g : N) w, ∀ᵐ x ∂μ, ∀ v, W.val (σ g w) x (R x g v) = R x g (W.val w x v)
  transport : ∀ g, ∃ (τ : X → X) (r : X → ℝ) (U : ∀ x, E (τ x) ≃ₗᵢ[ℂ] E x),
    Measure.QuasiMeasurePreserving τ μ μ ∧ (∀ᵐ x ∂μ, 0 ≤ r x) ∧
    (∀ u, ∀ᵐ x ∂μ, V.val (π g u) x = r x • U x (V.val u (τ x))) ∧
    (∀ w, ∀ᵐ x ∂μ, ∀ v, W.val (σ g w) x (U x v) = r x • U x (W.val w (τ x) v))

variable {V : Vectors μ b H} {W : Operators μ b K} (D : Actions N π σ V W)
include D

theorem Actions.kernel : ⁅N,N⁆ ≤ σ.ker := by
  rw [← commutator_image]
  rintro _ ⟨g,hg,rfl⟩
  rw [MonoidHom.mem_ker]
  apply LinearIsometryEquiv.ext
  intro w
  change σ (g : Γ) w = w
  apply W.ext_ae
  filter_upwards [D.scalar g hg, D.opN g w] with x hx ht
  obtain ⟨z,hz⟩ := hx
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (D.R x g).surjective v
  rw [ht, hz, hz, map_smul]

theorem Actions.move (u : H) (w : K)
    (hw : ∀ᵐ x ∂μ, W.val w x = field (V.val u x)) (g : Γ) :
    ‖σ g w - w‖ ≤ 3 * ‖π g u - u‖ := by
  obtain ⟨τ,r,U,hτ,hr,hv,ho⟩ := D.transport g
  obtain ⟨d,_,hi,he,hd⟩ := W.metric (σ g w) w
  have hb : ∀ᵐ x ∂μ, d x ^ 2 ≤ 9 * ‖V.val (π g u) x - V.val u x‖^2 := by
    filter_upwards [hτ.ae hw, hw, hr, hv u, ho w, hd] with x hx hy ht hz ha hdx
    have eq : W.val (σ g w) x = field (V.val (π g u) x) := by
      rw [hz, field_scale _ ht]
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨t,rfl⟩ := (U x).surjective v
      rw [ha, hx, ContinuousLinearMap.smul_apply, field_equivariant]
    rw [eq,hy] at hdx
    have hi' := pow_le_pow_left₀ hdx.1.1 (hdx.2 (field_lipschitz _ _)) 2
    rwa [mul_pow, show (3:ℝ)^2 = 9 by norm_num] at hi'
  have hu := V.metric (π g u) u
  have h := integral_mono_ae hi (hu.1.const_mul 9) hb
  rw [he, integral_const_mul, hu.2] at h
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, show (3:ℝ)^2 = 9 by norm_num]
  exact h

/-- Recover an actual vector of the original space close to u and fixed by
the ambient derived subgroup. The input s is any N-invariant operator field. -/
theorem Actions.back [Countable Γ] (u : H) (w : K)
    (hw : ∀ᵐ x ∂μ, W.val w x = field (V.val u x))
    (s : K) (hs : ∀ g ∈ N, σ g s = s) :
    ∃ y : H, (∀ g ∈ ⁅N,N⁆, π g y = y) ∧ ‖y - u‖ ≤ 7 * ‖s - w‖ := by
  have hh (g : N) : ∀ᵐ x ∂μ, ∀ v, W.val s x (D.R x g v) = D.R x g (W.val s x v) := by
    simpa only [hs g g.property] using D.opN g s
  obtain ⟨d,hd,hi,he,hb⟩ := W.metric s w
  have hc : ∀ᵐ x ∂μ, IsHSBound (W.val s x - field (V.val u x)) (d x) := by
    filter_upwards [hb,hw] with x hx h
    rw [← h]
    exact hx.1
  obtain ⟨f,hf,hfi,_,hfix,_,_,ht⟩ :=
    integrated D.R D.scalar b (V.val u) (V.obs u) (V.sq u) (W.val s) hh hd hi hc
  obtain ⟨y,hy⟩ := V.full f hf hfi
  refine ⟨y,?_,?_⟩
  · rw [← commutator_image]
    rintro _ ⟨g,hg,rfl⟩
    apply V.ext_ae
    filter_upwards [D.vecN g y, hfix, hy] with x hv hm h
    change V.val (π (g : Γ) y) x = V.val y x
    rw [hv,h,hm.1 g hg]
  · have hu : (∫ x, ‖f x - V.val u x‖ ^ 2 ∂μ) = ‖y-u‖^2 := by
      rw [← (V.metric y u).2]
      apply integral_congr_ae
      filter_upwards [hy] with x hx
      rw [hx]
    rwa [hu,he,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at ht

/-- The proof for a representation equipped with the two specified
realizations. The quotient hypothesis is exactly the premise of K.4.
Supplying such realizations for all representations is a separate theorem. -/
theorem Actions.fixed_vector [Countable Γ] [N.Normal] [CompleteSpace H] [CompleteSpace K]
    (h : Property (Γ ⧸ ⁅N,N⁆) (N.map (QuotientGroup.mk' ⁅N,N⁆)))
    (x : ℕ → H) (hu : ∀ n, ‖x n‖ = 1)
    (hx : ∀ g, Tendsto (fun n => ‖π g (x n) - x n‖) atTop (𝓝 0)) :
    ∃ v : H, v ≠ 0 ∧ ∀ g ∈ N, π g v = v := by
  choose w hw using fun n => rank_section V W (x n)
  have ha (g : Γ) : Tendsto (fun n => ‖σ g (w n) - w n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => D.move (x n) (w n) (hw n) g) ?_
    simpa using (hx g).const_mul 3
  obtain ⟨s,hs,ht⟩ := quotient_close h σ D.kernel w ha
  choose y hy hb using fun n => D.back (x n) (w n) (hw n) (s n) (hs n)
  refine second_application h π x hu hx y hy ?_
  exact squeeze_zero (fun _ => norm_nonneg _) hb (by simpa using ht.const_mul 7)

end LinearTest.Decomposed
