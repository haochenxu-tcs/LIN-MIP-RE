import Recovery.TAngle
import Mathlib.Analysis.Normed.Module.Convex

/-! # Projections onto fixed spaces for commuting root elements -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open Filter RelativeT
open scoped Topology InnerProductSpace

variable {G R E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : G →* E ≃ₗᵢ[ℂ] E)

def F (A : Set G) := fixed π (Subgroup.closure A)

instance (A : Set G) : CompleteSpace (F π A) :=
  (fixed_closed π (Subgroup.closure A)).completeSpace_coe

omit [CompleteSpace E] in
theorem F_iff {A : Set G} {x : E} :
    x ∈ F π A ↔ ∀ a ∈ A, π a x = x := by
  refine ⟨fun hx a ha => hx a (Subgroup.subset_closure ha),?_⟩
  intro h a ha
  induction ha using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => rw [map_one]; rfl
  | mul a b _ _ ha hb => rw [act_mul,hb,ha]
  | inv a _ ha =>
    apply (π a).injective
    rw [← act_mul,mul_inv_cancel,map_one,ha]
    rfl

def both (a b : R → G) := Set.range a ∪ Set.range b

omit [CompleteSpace E] in
theorem both_iff {a b : R → G} {x : E} :
    x ∈ F π (both a b) ↔ (∀ i, π (a i) x = x) ∧ (∀ i, π (b i) x = x) := by
  rw [F_iff]
  constructor
  · intro h
    exact ⟨fun i => h _ (.inl ⟨i,rfl⟩),fun i => h _ (.inr ⟨i,rfl⟩)⟩
  · rintro ⟨ha,hb⟩ _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ha i
    · exact hb i

def δ (g : G) (x : E) := ‖π g x-x‖

omit [CompleteSpace E] in
theorem δ_mul (g h : G) (x : E) : δ π (g*h) x ≤ δ π g x + δ π h x := by
  rw [δ,act_mul,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (π g x) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact le_rfl

omit [CompleteSpace E] in
theorem δ_inv (g : G) (x : E) : δ π g⁻¹ x = δ π g x := by
  rw [δ,← (π g).norm_map (π g⁻¹ x-x),map_sub,← act_mul,mul_inv_cancel,map_one]
  exact norm_sub_rev x (π g x)

omit [CompleteSpace E] in
theorem δ_near (g : G) (x y : E) (h : π g y = y) : δ π g x ≤ 2 * ‖x-y‖ := by
  unfold δ
  apply (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
  rw [two_mul,norm_sub_rev y]
  have he := (π g).norm_map (x-y)
  rw [map_sub,h] at he
  exact le_of_eq (by rw [he])

omit [CompleteSpace E] in
theorem δ_shift (g : G) (x y : E) : δ π g x ≤ δ π g y + 2 * ‖x-y‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (π g x) (π g y) x
  have h' := norm_sub_le_norm_sub_add_norm_sub (π g y) y x
  rw [← map_sub,LinearIsometryEquiv.norm_map] at h
  rw [norm_sub_rev y] at h'
  unfold δ
  linarith

omit [CompleteSpace E] in
theorem δ_conj (g h k : G) (e : h*g = g*k) (x : E) :
    δ π h (π g x) = δ π k x := by
  rw [δ,← act_mul,e,act_mul,← map_sub,LinearIsometryEquiv.norm_map]
  rfl

omit [CompleteSpace E] in
theorem preserved {A : Set G} (g : G) (h : ∀ a ∈ A, Commute g a)
    {x : E} (hx : x ∈ F π A) : π g x ∈ F π A := by
  rw [F_iff] at hx ⊢
  intro a ha
  rw [← act_mul,← (h a ha).eq,act_mul,hx a ha]

theorem proj_act {A : Set G} (g : G) (h : ∀ a ∈ A, Commute g a)
    (x : E) : proj (F π A) (π g x) = π g (proj (F π A) x) := by
  apply Submodule.eq_orthogonalProjection_of_mem_orthogonal
    (preserved π g h (proj_mem _ _))
  rw [← map_sub,Submodule.mem_orthogonal']
  intro y hy
  have h' := preserved π g⁻¹ (A := A) (fun a ha => (h a ha).inv_left) hy
  have he := (π g).inner_map_map (x-proj (F π A) x) (π g⁻¹ y)
  rw [← act_mul,mul_inv_cancel,map_one,proj_perp _ _ h'] at he
  exact he

theorem proj_stable {A B : Set G} (h : ∀ b ∈ B, ∀ a ∈ A, Commute b a)
    {x : E} (hx : x ∈ F π B) : proj (F π A) x ∈ F π B := by
  rw [F_iff] at hx ⊢
  intro b hb
  rw [← proj_act π b (h b hb),hx b hb]

theorem convex_fixed {A : Set G} (x : E) (B : ℝ)
    (h : ∀ g ∈ Subgroup.closure A, δ π g x ≤ B) :
    ‖x-proj (F π A) x‖ ≤ B := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let S := {y : E | ∃ g ∈ Subgroup.closure A, π g x = y}
  let K := closure (convexHull ℝ S)
  have hs (g : G) (hg : g ∈ Subgroup.closure A) : π g x ∈ K :=
    subset_closure (subset_convexHull ℝ S ⟨g,hg,rfl⟩)
  have hco : Convex ℝ K := (convex_convexHull ℝ S).closure
  have min (Z : Set E) (hc : IsClosed Z) (hk : Convex ℝ Z)
      (ha : ∀ g ∈ Subgroup.closure A, π g x ∈ Z) : K ⊆ Z :=
    closure_minimal (convexHull_min (by rintro _ ⟨g,hg,rfl⟩; exact ha g hg) hk) hc
  obtain ⟨w,hw,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_,hs 1 (Subgroup.one_mem _)⟩ isClosed_closure.isComplete hco 0
  simp only [zero_sub,norm_neg] at he
  have hwmin (y : E) (hy : y ∈ K) : ‖w‖ ≤ ‖y‖ := by
    rw [he]
    exact ciInf_le (show BddBelow (Set.range (fun z : K => ‖z.val‖)) from
      ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) (⟨y,hy⟩ : K)
  have hf : w ∈ F π A := by
    intro g hg
    have hgw : π g w ∈ K := by
      refine min ((π g) ⁻¹' K) (isClosed_closure.preimage (π g).continuous)
        (hco.linear_preimage (π g).toLinearEquiv.toLinearMap) ?_ hw
      intro a ha
      change π g (π a x) ∈ K
      exact act_mul π g a x ▸ hs (g*a) (Subgroup.mul_mem _ hg ha)
    have hhalf := hwmin _ (hco.midpoint_mem hgw hw)
    rw [midpoint_eq_smul_add, norm_smul, invOf_eq_inv, norm_inv, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2)] at hhalf
    have hp := parallelogram_law_with_norm ℝ (π g w) w
    rw [(π g).norm_map] at hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith only [hp, pow_le_pow_left₀ (norm_nonneg _) hhalf 2, norm_nonneg (π g w - w)]))
  have hb := min (Metric.closedBall x B) Metric.isClosed_closedBall (convex_closedBall _ _)
    (fun g hg => by rw [Metric.mem_closedBall,dist_eq_norm]; exact h _ hg) hw
  rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] at hb
  exact (proj_minimal _ _ hf).trans hb

structure Roots (a b : R → G) [AddGroup R] : Prop where
  addA : ∀ i j, a i * a j = a (i+j)
  addB : ∀ i j, b i * b j = b (i+j)
  comm : ∀ i j, Commute (a i) (b j)

variable [AddGroup R]

theorem both_near {a b : R → G} (hab : Roots a b) (x : E) (B : ℝ)
    (ha : ∀ i, δ π (a i) x ≤ B) (hb : ∀ i, δ π (b i) x ≤ B) :
    ‖x-proj (F π (both a b)) x‖ ≤ 2*B := by
  have h0 (f : R → G) (hf : ∀ i j, f i*f j = f (i+j)) : f 0 = 1 :=
    mul_left_cancel (show f 0 * f 0 = f 0 * 1 by rw [hf,zero_add,mul_one])
  have h1 : a 0 * b 0 = 1 := by rw [h0 a hab.addA,h0 b hab.addB,one_mul]
  have hmul (i j k l) : a i * b j * (a k * b l) = a (i+k) * b (j+l) := by
    rw [mul_assoc,← mul_assoc (b j),← (hab.comm k j).eq,mul_assoc,← mul_assoc,
      hab.addA,hab.addB]
  apply convex_fixed
  intro g hg
  have h : ∃ i j, g = a i * b j := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact ⟨i,0,by rw [h0 b hab.addB,mul_one]⟩
      · exact ⟨0,i,by rw [h0 a hab.addA,one_mul]⟩
    | one => exact ⟨0,0,h1.symm⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨i,j,rfl⟩
      rcases hy with ⟨k,l,rfl⟩
      exact ⟨_,_,hmul i j k l⟩
    | inv x _ hx =>
      rcases hx with ⟨i,j,rfl⟩
      exact ⟨-i,-j,inv_eq_of_mul_eq_one_right (by rw [hmul,add_neg_cancel,add_neg_cancel,h1])⟩
  obtain ⟨i,j,rfl⟩ := h
  rw [two_mul]
  exact (δ_mul π _ _ _).trans (add_le_add (ha i) (hb j))

end LinearTest.Kazhdan.Upgrade
