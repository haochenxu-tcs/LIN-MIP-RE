import Mathlib.Analysis.InnerProductSpace.Completion
import LinearTest.UniformFilter

/-! # A Hilbert space built from locally exact vector sequences (P J.1)
Only multiplicativity on an individual vector and on each fixed pair
of elements is required. Translation preserves that property. -/
noncomputable section
namespace LinearTest.Smooth
open Filter UniformSpace
open scoped Topology InnerProductSpace ComplexConjugate
variable {Γ : Type} [Group Γ] {E : ℕ → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (σ : ∀ i, Γ → (E i ≃ₗᵢ[ℂ] E i))

def laws (x : ∀ i, E i) : Prop :=
  ∀ g h : Γ, ∀ᶠ i in atTop, σ i g (σ i h (x i)) = σ i (g*h) (x i)

theorem translate {x : ∀ i, E i} (hx : laws σ x) (k : Γ) :
    laws σ (fun i => σ i k (x i)) := by
  intro g h
  filter_upwards [hx h k,hx g (h*k),hx (g*h) k] with i hh hg hgh
  rw [hh,hg,hgh,mul_assoc]

theorem laws_sub {x y : ∀ i, E i} (hx : laws σ x) (hy : laws σ y) :
    laws σ (fun i => x i - y i) := by
  intro g h
  filter_upwards [hx g h,hy g h] with i h₁ h₂
  rw [map_sub,map_sub,map_sub,h₁,h₂]

def vectors : Submodule ℂ (∀ i, E i) where
  carrier := {x | (∃ R : ℝ, ∀ i, ‖x i‖ ≤ R) ∧ laws σ x}
  zero_mem' := ⟨⟨0,fun _ => by simp⟩,fun g h => by simp⟩
  add_mem' := by
    rintro x y ⟨⟨R,hR⟩,hx⟩ ⟨⟨S,hS⟩,hy⟩
    refine ⟨⟨R+S,fun i => (norm_add_le _ _).trans (add_le_add (hR i) (hS i))⟩,?_⟩
    intro g h
    filter_upwards [hx g h,hy g h] with i h₁ h₂
    simp only [Pi.add_apply,map_add,h₁,h₂]
  smul_mem' := by
    rintro z x ⟨⟨R,hR⟩,hx⟩
    refine ⟨⟨‖z‖*R,fun i => ?_⟩,?_⟩
    · rw [Pi.smul_apply,norm_smul]
      exact mul_le_mul_of_nonneg_left (hR i) (norm_nonneg _)
    intro g h
    filter_upwards [hx g h] with i h₁
    simp only [Pi.smul_apply,map_smul,h₁]

abbrev U := Ultrafilter.of (atTop : Filter ℕ)

theorem u_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

theorem ip_lim (x y : vectors σ) : ∃ z : ℂ,
    Tendsto (fun i => ⟪x.val i,y.val i⟫_ℂ) (U : Filter ℕ) (𝓝 z) := by
  obtain ⟨R,hR⟩ := x.property.1
  obtain ⟨S,hS⟩ := y.property.1
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) (R*S)).ultrafilter_le_nhds
    (U.map (fun i => ⟪x.val i,y.val i⟫_ℂ)) (by
      rw [le_principal_iff]
      change ∀ᶠ i in (U : Filter ℕ), ⟪x.val i,y.val i⟫_ℂ ∈ Metric.closedBall 0 (R*S)
      exact Eventually.of_forall fun i => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (hR i) (hS i) (norm_nonneg _) ((norm_nonneg _).trans (hR i))))
  exact ⟨z,hz⟩

instance core : PreInnerProductSpace.Core ℂ (vectors σ) where
  inner x y := (ip_lim σ x y).choose
  conj_inner_symm x y := by
    refine tendsto_nhds_unique ?_ (ip_lim σ x y).choose_spec
    refine ((ip_lim σ y x).choose_spec.star).congr (fun i => ?_)
    exact inner_conj_symm _ _
  re_inner_nonneg x := by
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
      (ip_lim σ x x).choose_spec)
    exact Eventually.of_forall fun i => inner_self_nonneg (𝕜 := ℂ) (x := x.val i)
  add_left x y z := by
    refine tendsto_nhds_unique (ip_lim σ (x+y) z).choose_spec ?_
    simpa only [Submodule.coe_add,Pi.add_apply,inner_add_left] using
      ((ip_lim σ x z).choose_spec.add (ip_lim σ y z).choose_spec)
  smul_left x y r := by
    refine tendsto_nhds_unique (ip_lim σ (r • x) y).choose_spec ?_
    simpa only [Submodule.coe_smul_of_tower,Pi.smul_apply,inner_smul_left] using
      (ip_lim σ x y).choose_spec.const_mul (conj r)

instance sg : SeminormedAddCommGroup (vectors σ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance ips : InnerProductSpace ℂ (vectors σ) :=
  letI : NormedSpace ℂ (vectors σ) := InnerProductSpace.Core.toSeminormedSpace
  { core σ with norm_sq_eq_re_inner := fun x =>
      Real.sq_sqrt ((core σ).re_inner_nonneg x) }

theorem norm_lim (x : vectors σ) :
    Tendsto (fun i => ‖x.val i‖) (U : Filter ℕ) (𝓝 ‖x‖) := by
  have ht : Tendsto (fun i => (⟪x.val i,x.val i⟫_ℂ).re) (U : Filter ℕ)
      (𝓝 (⟪x,x⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (ip_lim σ x x).choose_spec
  have eqn {F : Type} [SeminormedAddCommGroup F] [InnerProductSpace ℂ F] (v : F) :
      (⟪v,v⟫_ℂ).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  simpa only [eqn,Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

def action (g : Γ) : vectors σ →ₗᵢ[ℂ] vectors σ where
  toFun x := ⟨fun i => σ i g (x.val i),by
    obtain ⟨⟨R,hR⟩,hx⟩ := x.property
    exact ⟨⟨R,fun i => by simpa using hR i⟩,translate σ hx g⟩⟩
  map_add' x y := Subtype.ext (funext fun i => map_add _ _ _)
  map_smul' z x := Subtype.ext (funext fun i => map_smul _ _ _)
  norm_map' x := by
    apply tendsto_nhds_unique _ (norm_lim σ x)
    exact (norm_lim σ _).congr fun i => (σ i g).norm_map (x.val i)

instance (priority := high) us : UniformSpace (vectors σ) :=
  (sg σ).toUniformSpace

instance (priority := high) ts : TopologicalSpace (vectors σ) :=
  (sg σ).toUniformSpace.toTopologicalSpace

abbrev H := Completion (vectors σ)

def run (g : Γ) : H σ → H σ := Completion.map (action σ g)

theorem run_vec (g : Γ) (x : vectors σ) :
    run σ g x = ↑(action σ g x) :=
  Completion.map_coe (action σ g).isometry.uniformContinuous _

@[fun_prop] theorem continuous_run (g : Γ) : Continuous (run σ g) := Completion.continuous_map

theorem equal (x y : vectors σ) (h : ∀ᶠ i in atTop, x.val i = y.val i) :
    (x : H σ) = y := by
  rw [← sub_eq_zero,← Completion.coe_sub,← norm_eq_zero,Completion.norm_coe]
  apply tendsto_nhds_unique (norm_lim σ (x-y))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.filter_mono u_le] with i hi
  simp only [Submodule.coe_sub,Pi.sub_apply,hi,sub_self,norm_zero]

theorem run_one (x : H σ) : run σ 1 x = x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_run σ _) continuous_id
  | ih x =>
    rw [run_vec]
    apply equal
    filter_upwards [x.property.2 1 1] with i hi
    rw [one_mul] at hi
    exact (σ i 1).injective hi

theorem run_mul (g h : Γ) (x : H σ) :
    run σ (g*h) x = run σ g (run σ h x) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_run σ _) ((continuous_run σ g).comp (continuous_run σ h))
  | ih x =>
    rw [run_vec,run_vec,run_vec]
    exact (equal σ _ _ (x.property.2 g h)).symm

section Lift
variable {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℂ F]

def extend (L : F →ₗᵢ[ℂ] F) : Completion F →ₗᵢ[ℂ] Completion F where
  toFun := Completion.map L
  map_add' x y := by
    refine Completion.induction_on₂ x y (isClosed_eq (Completion.continuous_map.comp
      (continuous_fst.add continuous_snd)) ((Completion.continuous_map.comp continuous_fst).add
      (Completion.continuous_map.comp continuous_snd))) ?_
    intro a b
    simp only [← Completion.coe_add,Completion.map_coe L.isometry.uniformContinuous,map_add]
  map_smul' z x := by
    refine Completion.induction_on x (isClosed_eq
      (Completion.continuous_map.comp (continuous_const.smul continuous_id))
      (continuous_const.smul Completion.continuous_map)) ?_
    intro a
    simp only [RingHom.id_apply,← Completion.coe_smul,Completion.map_coe L.isometry.uniformContinuous,
      map_smul]
  norm_map' x := by
    refine Completion.induction_on x (isClosed_eq
      Completion.continuous_map.norm continuous_norm) ?_
    intro a
    change ‖Completion.map L (a : Completion F)‖ = ‖(a : Completion F)‖
    rw [Completion.map_coe L.isometry.uniformContinuous,Completion.norm_coe,Completion.norm_coe]
    exact L.norm_map _

end Lift

def representation : Γ →* (H σ ≃ₗᵢ[ℂ] H σ) where
  toFun g := {
    toFun := run σ g
    invFun := run σ g⁻¹
    left_inv x := by rw [← run_mul,inv_mul_cancel,run_one]
    right_inv x := by rw [← run_mul,mul_inv_cancel,run_one]
    map_add' := map_add (extend (action σ g))
    map_smul' := map_smul (extend (action σ g))
    norm_map' := (extend (action σ g)).norm_map }
  map_one' := LinearIsometryEquiv.ext (run_one σ)
  map_mul' g h := LinearIsometryEquiv.ext (run_mul σ g h)

end LinearTest.Smooth
