import LinearTest.SmoothHilbert
import LinearTest.SmoothGap

/-!
# Transferring the approximate Poisson solution to local models

The normalized boundary gradients are bounded, even if the normalized
indicator itself is not bounded. No comparison of ambient model size
to the size of the set is needed.
-/
noncomputable section
namespace LinearTest.Smooth
open Filter UniformSpace RelativeT
open scoped Topology InnerProductSpace
variable {Γ I : Type} [Group Γ] [Fintype I] (a : I → Γ)

section
variable {E : ℕ → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (σ : ∀ i, Γ → (E i ≃ₗᵢ[ℂ] E i))

theorem inverse_law (g : Γ) (x : vectors σ) :
    ∀ᶠ i in atTop, (σ i g).symm (x.val i) = σ i g⁻¹ (x.val i) := by
  filter_upwards [x.property.2 g g⁻¹,x.property.2 1 1] with i hi hj
  rw [mul_inv_cancel] at hi
  rw [one_mul] at hj
  apply (σ i g).injective
  rw [LinearIsometryEquiv.apply_symm_apply,hi,(σ i 1).injective hj]

def backward (g : Γ) (x : vectors σ) : vectors σ :=
  ⟨fun i => (σ i g).symm (x.val i),by
    obtain ⟨⟨R,hR⟩,hx⟩ := x.property
    refine ⟨⟨R,fun i => by simpa using hR i⟩,?_⟩
    intro u v
    filter_upwards [inverse_law σ g x,translate σ hx g⁻¹ u v] with i hi h
    rw [hi]
    exact h⟩

def inc : vectors σ →ₗ[ℂ] H σ where
  toFun x := ↑x
  map_add' := Completion.coe_add
  map_smul' := Completion.coe_smul

theorem inc_action (g : Γ) (x : vectors σ) :
    inc σ (action σ g x) = representation σ g (inc σ x) := (run_vec σ g x).symm

theorem inc_backward (g : Γ) (x : vectors σ) :
    inc σ (backward σ g x) = (representation σ g).symm (inc σ x) := by
  apply (representation σ g).injective
  rw [← inc_action,LinearIsometryEquiv.apply_symm_apply]
  refine congrArg (inc σ) (Subtype.ext (funext fun i => ?_))
  exact LinearIsometryEquiv.apply_symm_apply (σ i g) (x.val i)

theorem transfer_bound (u : ∀ n, E n) (hu : laws σ u)
    (hb : ∀ n i, ‖σ n (a i) (u n) - u n‖ ≤ 1) :
    ∃ b : I → H σ, (∀ i, ‖b i‖ ≤ 1) ∧ ∀ z : vectors σ,
      Tendsto (fun n => ‖lap (σ n ∘ a) (u n - z.val n)‖) (U : Filter ℕ)
        (𝓝 ‖divergence (representation σ ∘ a) b - lap (representation σ ∘ a) (inc σ z)‖) := by
  let B (i : I) : vectors σ := ⟨fun n => σ n (a i) (u n) - u n,
    ⟨1,fun n => hb n i⟩,laws_sub σ (translate σ hu (a i)) hu⟩
  refine ⟨fun i => inc σ (B i),fun i => ?_,?_⟩
  · change ‖(B i : H σ)‖ ≤ 1
    rw [Completion.norm_coe]
    exact le_of_tendsto (norm_lim σ (B i)) (Eventually.of_forall fun n => hb n i)
  intro z
  let v (i : I) := B i - (action σ (a i) z - z)
  let w := ∑ i, (backward σ (a i) (v i) - v i)
  have hi : inc σ w = divergence (representation σ ∘ a) (fun i => inc σ (B i)) -
      lap (representation σ ∘ a) (inc σ z) := by
    rw [divergence,lap,← Finset.sum_sub_distrib]
    unfold w
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_sub,inc_backward,v,inc_action,Function.comp_apply]
    abel
  rw [← hi,show inc σ w = (w : H σ) from rfl,Completion.norm_coe]
  refine (norm_lim σ w).congr (fun n => congrArg norm ?_)
  change (∑ i, (backward σ (a i) (v i) - v i) : vectors σ).val n = _
  rw [Submodule.coe_sum,Finset.sum_apply,lap]
  apply Finset.sum_congr rfl
  intro i _
  change (σ n (a i)).symm (σ n (a i) (u n) - u n - (σ n (a i) (z.val n) - z.val n)) -
    (σ n (a i) (u n) - u n - (σ n (a i) (z.val n) - z.val n)) = _
  simp only [map_sub,Function.comp_apply]
  abel

end

theorem local_solution [Countable Γ] (h : Property Γ ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ R : Finset (Γ × Γ),
        ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
          (V : Γ → F ≃ₗᵢ[ℂ] F) (u : F),
          (∀ t ∈ R, V t.1 (V t.2 u) = V (t.1*t.2) u) →
          (∀ i, ‖V (a i) u - u‖ ≤ 1) →
          ∃ x : F, ‖x‖ < C ∧ ‖lap (V ∘ a) (u-x)‖ < ε := by
  classical
  obtain ⟨C,hC,hc⟩ := solve a h ha
  refine ⟨C,hC,fun ε he => ?_⟩
  by_contra! hn
  obtain ⟨f,hf⟩ := exists_surjective_nat (Γ × Γ)
  choose E nE iE σ u hu hb hbad using fun n : ℕ => hn ((Finset.range n).image f)
  letI : ∀ n, NormedAddCommGroup (E n) := nE
  letI : ∀ n, InnerProductSpace ℂ (E n) := iE
  have hl : laws σ u := by
    intro g k
    obtain ⟨m,hm⟩ := hf (g,k)
    filter_upwards [eventually_gt_atTop m] with n hnm
    exact hu n (g,k) (Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr hnm,hm⟩)
  obtain ⟨b,hb',ht⟩ := transfer_bound a σ u hl hb
  obtain ⟨v,hv,hv'⟩ := hc _ (representation σ) b hb' ε he
  have ho : IsOpen {x : H σ | ‖x‖ < C ∧ ‖divergence (representation σ ∘ a) b -
      lap (representation σ ∘ a) x‖ < ε} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.sub (lap_cont _)).norm continuous_const)
  obtain ⟨_,⟨hz,hz'⟩,⟨z,rfl⟩⟩ := Completion.denseRange_coe.inter_open_nonempty _ ho ⟨v,hv,hv'⟩
  change ‖(z : H σ)‖ < C at hz
  rw [Completion.norm_coe] at hz
  obtain ⟨n,hn,hne⟩ := (((norm_lim σ z).eventually_lt_const hz).and
    ((ht z).eventually_lt_const hz')).exists
  exact not_le_of_gt hne (hbad n (z.val n) hn)

end LinearTest.Smooth
