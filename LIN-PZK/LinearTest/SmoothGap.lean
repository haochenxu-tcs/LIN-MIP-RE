import LinearTest.UniformFilter

/-! # Uniform Laplacian gap from property (T). -/
noncomputable section
namespace LinearTest.Smooth
open UniformT RelativeT Filter Finset
open scoped Topology InnerProductSpace ENNReal

variable {Γ I : Type} [Group Γ] [Fintype I] (a : I → Γ)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Positive Laplacian, with no symmetry assumption on the labels. -/
def lap (V : I → F ≃ₗᵢ[ℂ] F) (x : F) :=
  ∑ i, ((V i).symm (V i x - x) - (V i x - x))

theorem lap_pair (V : I → F ≃ₗᵢ[ℂ] F) (x y : F) :
    ⟪lap V x,y⟫_ℂ = ∑ i, ⟪V i x - x,V i y - y⟫_ℂ := by
  rw [lap,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sub_left,inner_sub_right,← (V i).inner_map_map ((V i).symm _) y,
    LinearIsometryEquiv.apply_symm_apply]

theorem energy (V : I → F ≃ₗᵢ[ℂ] F) (x : F) :
    ∑ i, ‖V i x - x‖^2 ≤ ‖lap V x‖ * ‖x‖ := by
  have hi : (⟪lap V x,x⟫_ℂ).re = ∑ i, ‖V i x - x‖^2 := by
    rw [lap_pair,Complex.re_sum]
    exact sum_congr rfl fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [← hi]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

def operator (V : I → F ≃ₗᵢ[ℂ] F) : F →ₗ[ℂ] F where
  toFun := lap V
  map_add' x y := by
    simp only [lap,map_add,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show V i x + V i y - (x+y) = (V i x-x)+(V i y-y) by abel,map_add]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply,lap,map_smul,← smul_sub,smul_sum]

theorem lap_cont (V : I → F ≃ₗᵢ[ℂ] F) : Continuous (lap V) := by
  unfold lap
  fun_prop

theorem lap_sub (V : I → F ≃ₗᵢ[ℂ] F) (x y : F) :
    lap V (x-y) = lap V x - lap V y := map_sub (operator V) x y

theorem generators_gap (h : Property Γ ⊤) (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : E), ‖x‖ = 1 → x ∈ (fixed π ⊤)ᗮ →
      c ≤ ‖lap (π ∘ a) x‖ := by
  by_contra! hn
  choose E nE iE comp π x hx ho he using fun n : ℕ =>
    hn (1/((n:ℝ)+1)) (Nat.one_div_pos_of_nat)
  letI : ∀ i, NormedAddCommGroup (E i) := nE
  letI : ∀ i, InnerProductSpace ℂ (E i) := iE
  letI : ∀ i, CompleteSpace (E i) := comp
  have hs : ∀ g ∈ Set.range a, Tendsto (fun n => ‖π n g (x n) - x n‖) atTop (𝓝 0) := by
    rintro _ ⟨i,rfl⟩
    have hb (n : ℕ) : ‖π n (a i) (x n) - x n‖ ≤ Real.sqrt (1/((n:ℝ)+1)) := by
      apply Real.le_sqrt_of_sq_le
      have hu := energy (π n ∘ a) (x n)
      rw [hx,mul_one] at hu
      exact (single_le_sum (f := fun j => ‖(π n ∘ a) j (x n) - x n‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans (hu.trans (he n).le)
    exact squeeze_zero (fun _ => norm_nonneg _) hb
      (by simpa only [Real.sqrt_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.sqrt)
  let v (n : ℕ) := lp.single (E := E) 2 n (x n)
  have ht (g : Γ) : Tendsto (fun n =>
      ‖directSum π g (v n) - v n‖) atTop (𝓝 0) := by
    simpa only [v,displacement] using pointwise ha π x hs g
  obtain ⟨y,hy,hlim⟩ := close h (directSum π) v ht
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1)).exists
  have hf : y n n ∈ fixed (π n) ⊤ := fun g hg =>
    congrArg (fun b : lp E 2 => b n) (hy n g hg)
  have hd : ‖y n n - x n‖ < 1 := by
    have hh := (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (y n-v n) n).trans_lt hn
    change ‖y n n - lp.single (E := E) 2 n (x n) n‖ < 1 at hh
    rwa [lp.single_apply_self] at hh
  have hm := (Submodule.mem_orthogonal _ _).mp (ho n) _ hf
  have hj := norm_inner_le_norm (𝕜 := ℂ) (y n n - x n) (x n)
  rw [inner_sub_left,hm,zero_sub,norm_neg,inner_self_eq_norm_sq_to_K,hx,mul_one,RCLike.ofReal_one,one_pow,norm_one] at hj
  exact (not_lt_of_ge hj) hd


def divergence (V : I → F ≃ₗᵢ[ℂ] F) (b : I → F) :=
  ∑ i, ((V i).symm (b i) - b i)

theorem bound_divergence (V : I → F ≃ₗᵢ[ℂ] F) (b : I → F) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖divergence V b‖ ≤ Fintype.card I * (2:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  linarith only [hb i]

theorem div_closure [CompleteSpace F] (V : I → F ≃ₗᵢ[ℂ] F) (b : I → F) :
    divergence V b ∈ (LinearMap.range (operator V)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro z hz
  have h0 : ⟪lap V z,z⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hz _ ⟨z,rfl⟩
  rw [lap_pair] at h0
  have e : ∑ i, ‖V i z - z‖^2 = 0 := by
    have hh := congrArg Complex.re h0
    rw [Complex.re_sum,Complex.zero_re] at hh
    rw [← hh]
    exact sum_congr rfl (fun i _ => norm_sq_eq_re_inner (𝕜 := ℂ) _)
  rw [divergence,sum_inner]
  apply sum_eq_zero
  intro i hi
  have hv : V i z = z := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp e i hi)))
  rw [inner_sub_left,← (V i).inner_map_map ((V i).symm _) z,
    LinearIsometryEquiv.apply_symm_apply,hv,sub_self]

theorem gap (h : Property Γ ⊤) (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : E), x ∈ (fixed π ⊤)ᗮ →
      c * ‖x‖ ≤ ‖lap (π ∘ a) x‖ := by
  obtain ⟨c,hc,hg⟩ := generators_gap a h ha
  refine ⟨c,hc,?_⟩
  intro E _ _ _ π x hx
  by_cases hz : x = 0
  · rw [hz,norm_zero,mul_zero]
    exact norm_nonneg _
  have hp := norm_pos_iff.mpr hz
  let z := (‖x‖ : ℂ)⁻¹
  have hu : ‖z • x‖ = 1 := by
    rw [norm_smul,show ‖z‖ = ‖x‖⁻¹ by simp [z],inv_mul_cancel₀ hp.ne']
  have hh := hg E π (z • x) hu (Submodule.smul_mem _ _ hx)
  change c ≤ ‖operator (π ∘ a) (z • x)‖ at hh
  rw [map_smul,norm_smul,show ‖z‖ = ‖x‖⁻¹ by simp [z],← div_eq_inv_mul] at hh
  exact (le_div_iff₀ hp).mp hh

theorem solve (h : Property Γ ⊤) (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (b : I → E), (∀ i, ‖b i‖ ≤ 1) →
      ∀ ε : ℝ, 0 < ε → ∃ x : E, ‖x‖ < C ∧
        ‖divergence (π ∘ a) b - lap (π ∘ a) x‖ < ε := by
  obtain ⟨c,hc,hg⟩ := gap a h ha
  refine ⟨(Fintype.card I * (2:ℝ) + 1) / c, by positivity,?_⟩
  intro E _ _ _ π b hb ε hε
  have hd := div_closure (π ∘ a) b
  change _ ∈ closure (LinearMap.range (operator (π ∘ a)) : Set E) at hd
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp hd (min ε 1) (by positivity)
  rw [dist_eq_norm] at hv
  change ‖divergence (π ∘ a) b - lap (π ∘ a) v‖ < _ at hv
  let K := fixed π ⊤
  letI : CompleteSpace K := (fixed_closed π ⊤).completeSpace_coe
  let y := K.orthogonalProjection v
  have he : lap (π ∘ a) (y : E) = 0 := by
    unfold lap
    apply sum_eq_zero
    intro i _
    rw [Function.comp_apply,show π (a i) (y : E) = y from y.property _ (Subgroup.mem_top _)]
    simp
  have ht : lap (π ∘ a) (v-y) = lap (π ∘ a) v := by rw [lap_sub,he,sub_zero]
  refine ⟨v-y,?_,by rw [ht]; exact lt_of_lt_of_le hv (min_le_left _ _)⟩
  rw [lt_div_iff₀ hc,mul_comm]
  refine (hg E π _ (Submodule.sub_orthogonalProjection_mem_orthogonal v)).trans_lt ?_
  rw [ht]
  have hi := norm_sub_le_norm_sub_add_norm_sub (lap (π ∘ a) v) (divergence (π ∘ a) b) 0
  rw [sub_zero,sub_zero,norm_sub_rev,add_comm] at hi
  apply hi.trans_lt
  exact add_lt_add_of_le_of_lt (bound_divergence _ _ hb) (hv.trans_le (min_le_right _ _))

end LinearTest.Smooth
