import LinearTest.InternalConjugation

/-! # The generator energy inequality in P L.2 -/
noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Center Filter UniformSpace
open scoped Matrix Topology InnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {G J : Type} [Group G] {s : J → G}

section Abstract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : G →* (E ≃ₗᵢ[ℂ] E))

theorem generated_bound (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E) (r : ℝ), 0 ≤ r →
      (∀ j, ‖π (s j) x - x‖ ≤ r) → ‖π g x - x‖ ≤ C * r := by
  have hg : g ∈ Subgroup.closure (Set.range s) := by rw [hs]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    exact ⟨1,zero_le_one,fun x r _ h => by simpa only [one_mul] using h j⟩
  | one =>
    refine ⟨0,le_rfl,fun x r _ _ => ?_⟩
    rw [map_one,zero_mul]
    exact le_of_eq (norm_sub_eq_zero_iff.mpr rfl)
  | mul a b _ _ ha hb =>
    obtain ⟨A,hA,ha⟩ := ha
    obtain ⟨B,hB,hb⟩ := hb
    refine ⟨B+A,add_nonneg hB hA,fun x r hr h => ?_⟩
    rw [RelativeT.act_mul,add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (π a x) _).trans
      (add_le_add ?_ (ha x r hr h))
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hb x r hr h
  | inv a _ ha =>
    obtain ⟨A,hA,ha⟩ := ha
    refine ⟨A,hA,fun x r hr h => ?_⟩
    rw [← (π a).norm_map (π a⁻¹ x - x), map_sub, ← RelativeT.act_mul,
      mul_inv_cancel, map_one]
    change ‖x - π a x‖ ≤ _
    rw [norm_sub_rev]
    exact ha x r hr h

variable [CompleteSpace E]

def project : E →L[ℂ] E :=
  let K := RelativeT.fixed π ⊤
  letI : CompleteSpace K := (RelativeT.fixed_closed π ⊤).completeSpace_coe
  K.subtypeL.comp K.orthogonalProjection

theorem project_fixed (x : E) : project π x ∈ RelativeT.fixed π ⊤ :=
  let K := RelativeT.fixed π ⊤
  letI : CompleteSpace K := (RelativeT.fixed_closed π ⊤).completeSpace_coe
  (K.orthogonalProjection x).property

theorem project_self {x : E} (hx : x ∈ RelativeT.fixed π ⊤) : project π x = x := by
  let K := RelativeT.fixed π ⊤
  letI : CompleteSpace K := (RelativeT.fixed_closed π ⊤).completeSpace_coe
  exact congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self (⟨x,hx⟩ : K))

theorem project_action (g : G) (x : E) : project π (π g x) = project π x := by
  let K := RelativeT.fixed π ⊤
  letI : CompleteSpace K := (RelativeT.fixed_closed π ⊤).completeSpace_coe
  have he := RelativeT.project_action π K (RelativeT.fixed_invariant π ⊤) g x
  exact (congrArg Subtype.val he).trans ((project_fixed π x) g (Subgroup.mem_top _))

theorem project_nearest (x y : E) (hy : y ∈ RelativeT.fixed π ⊤) :
    ‖x - project π x‖ ≤ ‖y - x‖ := by
  let K := RelativeT.fixed π ⊤
  letI : CompleteSpace K := (RelativeT.fixed_closed π ⊤).completeSpace_coe
  change ‖x - K.orthogonalProjection x‖ ≤ _
  rw [Submodule.orthogonalProjection_minimal,norm_sub_rev y]
  have hb : BddBelow (Set.range (fun z : K => ‖x - z.val‖)) :=
    ⟨0,by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hb (⟨y,hy⟩ : K)

theorem generator_gap [Countable G] (h : RelativeT.Property G ⊤)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x : E) (r : ℝ), 0 ≤ r →
      (∀ j, ‖π (s j) x - x‖ ≤ r) → k * ‖x - project π x‖ ≤ r := by
  obtain ⟨S,c,hc,hd⟩ := RelativeT.finite_displacement
    ((RelativeT.property_iff_finiteTests G ⊤).mp h) π
  choose C hC hbound using generated_bound π hs
  let K := 1 + ∑ g ∈ S, C g
  have hk : 0 < K := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun g _ => hC g)
  refine ⟨c/K,div_pos hc hk,fun x r hr htest => ?_⟩
  obtain ⟨y,hy,g,hg,he⟩ := hd x
  have hcg : C g ≤ K := (Finset.single_le_sum (f := C) (fun g _ => hC g) hg).trans
    (le_add_of_nonneg_left zero_le_one)
  rw [div_mul_eq_mul_div,div_le_iff₀ hk,mul_comm r]
  exact (mul_le_mul_of_nonneg_left (project_nearest π x y hy) hc.le).trans
    (he.trans ((hbound g x r hr htest).trans (mul_le_mul_of_nonneg_right hcg hr)))

theorem generator_energy [Fintype J] [Countable G] (h : RelativeT.Property G ⊤)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : E,
      k^2 * ‖x - project π x‖^2 ≤ ∑ j, ‖π (s j) x - x‖^2 := by
  obtain ⟨k,hk,ht⟩ := generator_gap π h hs
  refine ⟨k,hk,fun x => ?_⟩
  let d (j : J) := ‖π (s j) x - x‖^2
  have hd (j : J) : 0 ≤ d j := sq_nonneg _
  have he : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => hd j
  have ht' := ht x (Real.sqrt (∑ j, d j)) (Real.sqrt_nonneg _) (fun j => by
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=d) (fun i _ => hd i)
      (Finset.mem_univ j)))
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg hk.le (norm_nonneg _)) ht' 2).trans_eq (Real.sq_sqrt he)

end Abstract

variable {U : Ultrafilter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {ρ : G → ∀ i, unitaryGroup (X i) ℂ} (hρ : Multiplicative U ρ)

theorem displacement (g : G) (A : Seq U X) :
    Tendsto (fun i => ‖(ρ g i).val * A.val i - A.val i * (ρ g i).val‖ /
      Real.sqrt (Fintype.card (X i) : ℝ)) (U : Filter ℕ)
      (𝓝 ‖action hρ g (A : Space U X) - (A : Space U X)‖) := by
  rw [action_coe,← Completion.coe_sub,Completion.norm_coe]
  refine (tendsto_norm (conjSeq (ρ g) A - A)).congr' (Eventually.of_forall fun i => ?_)
  change ‖act (ρ g i) (A.val i) - A.val i‖ / _ = _
  rw [← norm_vec]
  exact congrArg (· / Real.sqrt (Fintype.card (X i) : ℝ)) (norm_move (ρ g i) (A.val i))

theorem fixed_iff (hs : Subgroup.closure (Set.range s) = ⊤) (A : Seq U X) :
    (A : Space U X) ∈ RelativeT.fixed (action hρ) ⊤ ↔ ∀ j,
      Tendsto (fun i => ‖(ρ (s j) i).val * A.val i - A.val i * (ρ (s j) i).val‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) (U : Filter ℕ) (𝓝 0) := by
  constructor
  · intro ha j
    have ht := displacement hρ (s j) A
    rwa [ha _ (Subgroup.mem_top _),sub_self,norm_zero] at ht
  · intro ha g _
    obtain ⟨C,_,hc⟩ := generated_bound (action hρ) hs g
    have ht := hc (A : Space U X) 0 le_rfl (fun j =>
      le_of_eq (tendsto_nhds_unique (displacement hρ (s j) A) (ha j)))
    rw [mul_zero] at ht
    exact norm_sub_eq_zero_iff.mp (le_antisymm ht (norm_nonneg _))

theorem lazy_energy [Fintype J] [Countable G] (h : RelativeT.Property G ⊤)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : Space U X,
      k^2 / (4 * Fintype.card J) * ‖x - project (action hρ) x‖^2 ≤
        (1 / (4 * Fintype.card J)) * ∑ j, ‖action hρ (s j) x - x‖^2 := by
  obtain ⟨k,hk,he⟩ := generator_energy (action hρ) h hs
  refine ⟨k,hk,fun x => ?_⟩
  rw [div_mul_eq_mul_div, one_div, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (he x) (by positivity)

end LinearTest.Internal
