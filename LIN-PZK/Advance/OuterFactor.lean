import LinearTest.SmoothProduct
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Products of an arbitrary Kazhdan subgroup and a normalized Kazhdan
subgroup. We do not suppose that either map into the product is injective. -/
noncomputable section
namespace LinearTest.Hon.Generate.OuterKit
open RelativeT Filter Levi
open scoped Topology Classical Pointwise
variable {A B G I : Type} [Group A] [Group B] [Group G]

theorem range_generated (f : A →* G) (v : I → A)
    (hv : Subgroup.closure (Set.range v) = ⊤) :
    Subgroup.closure (Set.range (fun i => f (v i))) = f.range := by
  change Subgroup.closure (Set.range (f ∘ v)) = _
  rw [Set.range_comp,← MonoidHom.map_closure,hv,← MonoidHom.range_eq_map]

theorem on_generators (f : A →* G) (v : I → A)
    (hv : Subgroup.closure (Set.range v) = ⊤) (S : Subgroup G)
    (hs : ∀ i, f (v i) ∈ S) : f.range ≤ S := by
  rw [← range_generated f v hv]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact hs i

theorem conjugates (f : A →* G) (v : I → A)
    (hv : Subgroup.closure (Set.range v) = ⊤) (x : G)
    (hs : ∀ i, x * f (v i) * x⁻¹ ∈ f.range) :
    ∀ y ∈ f.range, x * y * x⁻¹ ∈ f.range :=
  show f.range ≤ f.range.comap (MulAut.conj x).toMonoidHom from
    on_generators f v hv _ hs

theorem normalizes (f : A →* G) (v : I → A)
    (hv : Subgroup.closure (Set.range v) = ⊤) (x : G)
    (hs : ∀ i, x * f (v i) * x⁻¹ ∈ f.range)
    (ht : ∀ i, x⁻¹ * f (v i) * x ∈ f.range) : x ∈ f.range.normalizer := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨conjugates f v hv x hs y,fun hy => ?_⟩
  have h := conjugates f v hv x⁻¹ (by simpa only [inv_inv] using ht) _ hy
  simpa only [inv_inv,inv_mul_cancel_right,← mul_assoc,inv_mul_cancel,one_mul] using h

theorem factor (f : A →* G) (g : B →* G)
    (hn : g.range ≤ f.range.normalizer) (hg : f.range ⊔ g.range = ⊤) (x : G) :
    ∃ a b, f a * g b = x := by
  have hx : x ∈ (↑(f.range ⊔ g.range) : Set G) := by rw [hg]; exact Subgroup.mem_top _
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ hn] at hx
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := hx
  exact ⟨a,b,he⟩

theorem factor_property (f : A →* G) (g : B →* G)
    (ha : Property A ⊤) (hb : Property B ⊤)
    (hf : ∀ x : G, ∃ a b, f a * g b = x) : Property G ⊤ := by
  intro E _ _ _ π v hu hv
  have hm (x : ℕ → G) : x ∈ slow π v := by
    choose a b h using fun n => hf (x n)
    have h₁ : (fun n => f (a n)) ∈ slow π v :=
      UniformT.uniform (E := fun _ => E) ha (fun _ => π.comp f) v (fun y => hv (f y)) a
    have h₂ : (fun n => g (b n)) ∈ slow π v :=
      UniformT.uniform (E := fun _ => E) hb (fun _ => π.comp g) v (fun y => hv (g y)) b
    have he : (fun n => f (a n)) * (fun n => g (b n)) = x := funext h
    rw [← he]
    exact (slow π v).mul_mem h₁ h₂
  by_contra hn
  have far (n : ℕ) : ∃ x, 1/2 < ‖π x (v n) - v n‖ := by
    by_contra! hf'
    have hk := Internal.project_mem π (v n) (Metric.closedBall (v n) (1/2))
      Metric.isClosed_closedBall (convex_closedBall _ _) (fun x => by
        rw [Metric.mem_closedBall,dist_eq_norm]
        exact hf' x)
    refine hn ⟨Internal.project π (v n),?_,Internal.project_fixed π _⟩
    intro hz
    rw [hz,Metric.mem_closedBall,dist_eq_norm,zero_sub,norm_neg,hu] at hk
    norm_num at hk
  choose x hx using far
  have ht : Tendsto (fun n => ‖π (x n) (v n) - v n‖) atTop (𝓝 0) := hm x
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).exists
  exact not_lt_of_ge hn.le (hx n)

end LinearTest.Hon.Generate.OuterKit
