import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Relative property (T) and approximation by fixed vectors

For the countable discrete groups of P K.4 and E E.4 use the sequential
form of relative property (T). The complement of the fixed space is a
representation of the whole group when the subgroup is normal.
-/

noncomputable section
namespace LinearTest.RelativeT
open Filter
open scoped Topology InnerProductSpace

def Property (Γ : Type) [Group Γ] (N : Subgroup Γ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : ℕ → E), (∀ n, ‖x n‖ = 1) →
    (∀ g, Tendsto (fun n => ‖π g (x n) - x n‖) atTop (𝓝 0)) →
    ∃ v : E, v ≠ 0 ∧ ∀ g ∈ N, π g v = v

section Structural

variable {Γ : Type} [Group Γ] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (A : Subgroup Γ)

/-- The simultaneous fixed space. -/
def fixed : Submodule ℂ E where
  carrier := {x | ∀ g ∈ A, π g x = x}
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add, hx g hg, hy g hg]
  zero_mem' := by intro g _; exact map_zero _
  smul_mem' := by
    intro r x hx g hg
    rw [map_smul, hx g hg]

theorem fixed_closed : IsClosed (fixed π A : Set E) := by
  have he : (fixed π A : Set E) = ⋂ g ∈ A, {x | π g x = x} := by
    ext x
    change (∀ g ∈ A, π g x = x) ↔ _
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
  rw [he]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (π g).continuous continuous_id

theorem act_mul (g h : Γ) (x : E) : π (g*h) x = π g (π h x) := by
  rw [map_mul]
  rfl

/-- Restrict a unitary representation to a stable subspace. -/
def restrictAction (W : Submodule ℂ E)
    (hW : ∀ g : Γ, ∀ x ∈ W, π g x ∈ W) : Γ →* (W ≃ₗᵢ[ℂ] W) where
  toFun g := {
    toFun x := ⟨π g x, hW g x x.property⟩
    invFun x := ⟨π g⁻¹ x, hW g⁻¹ x x.property⟩
    map_add' x y := Subtype.ext (map_add (π g) (x : E) (y : E))
    map_smul' r x := Subtype.ext (map_smul (π g) r (x : E))
    norm_map' x := (π g).norm_map (x : E)
    left_inv x := by
      apply Subtype.ext
      change π g⁻¹ (π g (x : E)) = (x : E)
      rw [← act_mul, inv_mul_cancel, map_one]
      rfl
    right_inv x := by
      apply Subtype.ext
      change π g (π g⁻¹ (x : E)) = (x : E)
      rw [← act_mul, mul_inv_cancel, map_one]
      rfl }
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change π 1 (x : E) = (x : E)
    rw [map_one]
    rfl
  map_mul' g h := LinearIsometryEquiv.ext fun x => Subtype.ext (act_mul π g h (x : E))

variable [nA : A.Normal]

theorem fixed_invariant (g : Γ) (x : E) (hx : x ∈ fixed π A) :
    π g x ∈ fixed π A := by
  intro h hh
  have hg : π (g⁻¹ * h * g) x = x := hx _ (nA.conj_mem' h hh g)
  calc
    π h (π g x) = π (h * g) x := (act_mul π h g x).symm
    _ = π (g * (g⁻¹ * h * g)) x := by simp [mul_assoc]
    _ = π g x := by rw [act_mul, hg]

def restrictFixed : Γ →* (fixed π A ≃ₗᵢ[ℂ] fixed π A) :=
  restrictAction π (fixed π A) (fixed_invariant π A)

theorem restrictFixed_apply (g : Γ) (x : fixed π A) :
    ↑(restrictFixed π A g x) = π g (x : E) := rfl


/-- Orthogonal complements of stable subspaces are stable by unitarity. -/
theorem orthogonal_invariant (W : Submodule ℂ E) (hW : ∀ g : Γ, ∀ x ∈ W, π g x ∈ W)
    (g : Γ) (x : E) (hx : x ∈ Wᗮ) : π g x ∈ Wᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have he : π g (π g⁻¹ y) = y := by
    rw [← act_mul, mul_inv_cancel, map_one]
    rfl
  calc
    ⟪y, π g x⟫_ℂ = ⟪π g (π g⁻¹ y), π g x⟫_ℂ := by rw [he]
    _ = ⟪π g⁻¹ y, x⟫_ℂ := (π g).inner_map_map _ _
    _ = 0 := hx _ (hW _ _ hy)

/-- The orthogonal projection is equivariant. -/
theorem project_action (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (hW : ∀ g : Γ, ∀ x ∈ W, π g x ∈ W) (g : Γ) (x : E) :
    W.orthogonalProjection (π g x) = restrictAction π W hW g (W.orthogonalProjection x) := by
  apply Subtype.ext
  change ↑(W.orthogonalProjection (π g x)) = π g (W.orthogonalProjection x)
  apply Submodule.eq_orthogonalProjection_of_mem_orthogonal (hW g _ (W.orthogonalProjection x).property)
  rw [← map_sub]
  exact orthogonal_invariant π W hW g _ (Submodule.sub_orthogonalProjection_mem_orthogonal x)

theorem project_displacement (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (hW : ∀ g : Γ, ∀ x ∈ W, π g x ∈ W) (g : Γ) (x : E) :
    ‖restrictAction π W hW g (W.orthogonalProjection x) - W.orthogonalProjection x‖ ≤
      ‖π g x - x‖ := by
  rw [← project_action, ← map_sub]
  exact (W.orthogonalProjection.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) W.orthogonalProjection_norm_le)

end Structural

/-- In a representation with no nonzero N-fixed vectors, any sequence
with displacements tending to zero must tend to zero in norm. Normalize
along a subsequence bounded away from zero to invoke relative property (T). -/
theorem vanish {Γ : Type} [Group Γ] {N : Subgroup Γ} (h : Property Γ N)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : Γ →* (E ≃ₗᵢ[ℂ] E))
    (hf : ∀ v : E, (∀ g ∈ N, π g v = v) → v = 0)
    (x : ℕ → E) (ha : ∀ g, Tendsto (fun n => ‖π g (x n) - x n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hn
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hle (n : ℕ) : ε ≤ ‖x (φ n)‖ := le_of_not_gt (hp n)
  let y : ℕ → E := fun n => (‖x (φ n)‖ : ℂ)⁻¹ • x (φ n)
  have hu (n : ℕ) : ‖y n‖ = 1 := by
    unfold y
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (he.trans_le (hle n)).ne'
  have hdisp (g : Γ) : Tendsto (fun n => ‖π g (y n) - y n‖) atTop (𝓝 0) := by
    have hb (n : ℕ) : ‖π g (y n) - y n‖ ≤ ‖π g (x (φ n)) - x (φ n)‖ / ε := by
      unfold y
      rw [map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (norm_nonneg _) he (hle n)
    apply squeeze_zero (fun _ => norm_nonneg _) hb
    simpa only [zero_div] using ((ha g).comp hφ.tendsto_atTop).div_const ε
  obtain ⟨v, hv, hv'⟩ := h E π y hu hdisp
  exact hv (hf v hv')

/-- Quantitative consequence needed twice in P K.4 and E E.4.
No boundedness of the input sequence is necessary. -/
theorem close {Γ : Type} [Group Γ] {N : Subgroup Γ} [N.Normal] (h : Property Γ N)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : ℕ → E)
    (ha : ∀ g, Tendsto (fun n => ‖π g (x n) - x n‖) atTop (𝓝 0)) :
    ∃ y : ℕ → E, (∀ n, ∀ g ∈ N, π g (y n) = y n) ∧
      Tendsto (fun n => ‖y n - x n‖) atTop (𝓝 0) := by
  let K := fixed π N
  letI : CompleteSpace K := (fixed_closed π N).completeSpace_coe
  have hi := orthogonal_invariant π K (fixed_invariant π N)
  let ρ := restrictAction π Kᗮ hi
  have hf (v : Kᗮ) (hv : ∀ g ∈ N, ρ g v = v) : v = 0 := by
    have hK : (v : E) ∈ K := fun g hg => congrArg Subtype.val (hv g hg)
    exact Subtype.ext (Submodule.disjoint_def.mp K.orthogonal_disjoint _ hK v.property)
  have hd (g : Γ) : Tendsto (fun n =>
      ‖ρ g (Kᗮ.orthogonalProjection (x n)) - Kᗮ.orthogonalProjection (x n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => project_displacement π Kᗮ hi g (x n)) (ha g)
  have hz := vanish h ρ hf (fun n => Kᗮ.orthogonalProjection (x n)) hd
  refine ⟨fun n => ↑(K.orthogonalProjection (x n)), fun n => (K.orthogonalProjection (x n)).property,
    hz.congr ?_⟩
  intro n
  rw [Submodule.coe_norm, Submodule.orthogonalProjection_orthogonal_val, norm_sub_rev]


/-- Ordinary finite-set definition of relative property (T) for a discrete pair. -/
def FiniteTests (Γ : Type) [Group Γ] (N : Subgroup Γ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : Γ →* (E ≃ₗᵢ[ℂ] E)),
    (∀ (S : Finset Γ) (ε : ℝ), 0 < ε →
      ∃ x : E, ‖x‖ = 1 ∧ ∀ g ∈ S, ‖π g x - x‖ < ε) →
    ∃ v : E, v ≠ 0 ∧ ∀ g ∈ N, π g v = v

theorem property_iff_finiteTests (Γ : Type) [Group Γ] [Countable Γ] (N : Subgroup Γ) :
    Property Γ N ↔ FiniteTests Γ N := by
  classical
  constructor
  · intro h E _ _ _ π hπ
    obtain ⟨f, hf⟩ := exists_surjective_nat Γ
    choose x hx htest using fun n : ℕ =>
      hπ ((Finset.range n).image f) (1 / ((n : ℝ) + 1)) (Nat.one_div_pos_of_nat)
    refine h E π x hx fun g => ?_
    obtain ⟨m, rfl⟩ := hf g
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [eventually_gt_atTop m,
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he] with n hn hε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (htest n _ (Finset.mem_image_of_mem f (Finset.mem_range.mpr hn))).trans hε
  · intro h E _ _ _ π x hx hπ
    refine h E π fun S ε he => ?_
    have ht : ∀ᶠ n in atTop, ∀ g ∈ S, ‖π g (x n) - x n‖ < ε :=
      (eventually_all_finset S).mpr fun g _ => (hπ g).eventually_lt_const he
    obtain ⟨n, hn⟩ := ht.exists
    exact ⟨x n, hx n, hn⟩

/-- Explicit quantifier order for the finite displacement bound. A given
representation admits one finite test set and one positive constant, both
independent of the vector. -/
theorem finite_displacement {Γ : Type} [Group Γ] {N : Subgroup Γ} [N.Normal]
    (h : FiniteTests Γ N) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : Γ →* (E ≃ₗᵢ[ℂ] E)) :
    ∃ (S : Finset Γ) (c : ℝ), 0 < c ∧ ∀ x : E,
      ∃ y ∈ fixed π N, ∃ g ∈ S, c * ‖y - x‖ ≤ ‖π g x - x‖ := by
  classical
  let K := fixed π N
  letI : CompleteSpace K := (fixed_closed π N).completeSpace_coe
  have hi := orthogonal_invariant π K (fixed_invariant π N)
  let ρ := restrictAction π Kᗮ hi
  have no : ¬ ∀ (S : Finset Γ) (ε : ℝ), 0 < ε →
      ∃ x : Kᗮ, ‖x‖ = 1 ∧ ∀ g ∈ S, ‖ρ g x - x‖ < ε := by
    intro htest
    obtain ⟨v, hv, hN⟩ := h Kᗮ ρ htest
    have hK : (v : E) ∈ K := fun g hg => congrArg Subtype.val (hN g hg)
    exact hv (Subtype.ext (Submodule.disjoint_def.mp K.orthogonal_disjoint _ hK v.property))
  push_neg at no
  obtain ⟨S, c, hc, htest⟩ := no
  refine ⟨insert 1 S, c, hc, fun x =>
    ⟨↑(K.orthogonalProjection x), (K.orthogonalProjection x).property, ?_⟩⟩
  let z : Kᗮ := Kᗮ.orthogonalProjection x
  have he : ‖(K.orthogonalProjection x : E) - x‖ = ‖z‖ := by
    rw [norm_sub_rev]
    unfold z
    rw [Submodule.coe_norm, Submodule.orthogonalProjection_orthogonal_val]
  rw [he]
  by_cases hz : z = 0
  · exact ⟨1, Finset.mem_insert_self _ _, by rw [hz, norm_zero, mul_zero]; exact norm_nonneg _⟩
  let u := (‖z‖ : ℂ)⁻¹ • z
  have hp := norm_pos_iff.mpr hz
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨g, hg, hd⟩ := htest u hu
  refine ⟨g, Finset.mem_insert_of_mem hg, le_trans ?_ (project_displacement π Kᗮ hi g x)⟩
  unfold u at hd
  rw [map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hp.le, ← div_eq_inv_mul] at hd
  exact (le_div_iff₀ hp).mp hd

end LinearTest.RelativeT
