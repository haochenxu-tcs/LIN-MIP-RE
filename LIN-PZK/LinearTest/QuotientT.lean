import LinearTest.RelativeT
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The two uses of relative property (T) in P K.4 / E E.4

First descend a representation trivial on A and approximate by N-fixed
vectors. For the second use restrict to the A-fixed space. Approximating
vectors there need not be unit vectors.
-/
noncomputable section
namespace LinearTest.RelativeT
open Filter
open scoped Topology

variable {Γ : Type} [Group Γ] {A N : Subgroup Γ} [A.Normal] [nN : N.Normal]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem quotient_close
    (h : Property (Γ ⧸ A) (N.map (QuotientGroup.mk' A)))
    (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (hA : A ≤ π.ker) (x : ℕ → E)
    (hx : ∀ g, Tendsto (fun n => ‖π g (x n) - x n‖) atTop (𝓝 0)) :
    ∃ y : ℕ → E, (∀ n, ∀ g ∈ N, π g (y n) = y n) ∧
      Tendsto (fun n => ‖y n - x n‖) atTop (𝓝 0) := by
  haveI := nN.map (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A)
  let ρ := QuotientGroup.lift A π hA
  have hπ (g : Γ) : ρ (QuotientGroup.mk' A g) = π g := QuotientGroup.lift_mk' A hA g
  have hρ (k : Γ ⧸ A) : Tendsto (fun n => ‖ρ k (x n) - x n‖) atTop (𝓝 0) := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective A k
    rw [hπ]
    exact hx g
  obtain ⟨y,hy,ht⟩ := close h ρ x hρ
  exact ⟨y, fun n g hg => by
    rw [← hπ]
    exact hy n _ (Subgroup.mem_map.mpr ⟨g,hg,rfl⟩), ht⟩

omit [CompleteSpace E] in
theorem near_invariant (π : Γ →* (E ≃ₗᵢ[ℂ] E)) {x y : ℕ → E}
    (hx : ∀ g, Tendsto (fun n => ‖π g (x n) - x n‖) atTop (𝓝 0))
    (hy : Tendsto (fun n => ‖y n - x n‖) atTop (𝓝 0)) (g : Γ) :
    Tendsto (fun n => ‖π g (y n) - y n‖) atTop (𝓝 0) := by
  have b (n : ℕ) : ‖π g (y n) - y n‖ ≤
      ‖y n - x n‖ + (‖π g (x n) - x n‖ + ‖y n - x n‖) := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (π g (x n)) _).trans
    rw [← map_sub, (π g).norm_map]
    exact add_le_add le_rfl ((norm_sub_le_norm_sub_add_norm_sub _ (x n) _).trans
      (add_le_add le_rfl (norm_sub_rev _ _).le))
  exact squeeze_zero (fun _ => norm_nonneg _) b (by simpa using hy.add ((hx g).add hy))

theorem second_application
    (h : Property (Γ ⧸ A) (N.map (QuotientGroup.mk' A)))
    (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : ℕ → E) (hu : ∀ n, ‖x n‖ = 1)
    (hx : ∀ g, Tendsto (fun n => ‖π g (x n) - x n‖) atTop (𝓝 0))
    (y : ℕ → E) (hfix : ∀ n, ∀ g ∈ A, π g (y n) = y n)
    (hy : Tendsto (fun n => ‖y n - x n‖) atTop (𝓝 0)) :
    ∃ v : E, v ≠ 0 ∧ ∀ g ∈ N, π g v = v := by
  let W := fixed π A
  letI : CompleteSpace W := (fixed_closed π A).completeSpace_coe
  let ρ := restrictFixed π A
  have hA : A ≤ ρ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    apply LinearIsometryEquiv.ext
    intro z
    exact Subtype.ext (z.property g hg)
  let w : ℕ → W := fun n => ⟨y n,hfix n⟩
  have hw (g : Γ) : Tendsto (fun n => ‖ρ g (w n) - w n‖) atTop (𝓝 0) :=
    near_invariant π hx hy g
  obtain ⟨z,hz,ht⟩ := quotient_close h ρ hA w hw
  have hp : Tendsto (fun n => ‖(z n : E) - x n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) (fun n =>
      norm_sub_le_norm_sub_add_norm_sub (z n : E) (y n) (x n)) ?_
    have ht' : Tendsto (fun n => ‖(z n : E) - y n‖) atTop (𝓝 0) := ht
    simpa using ht'.add hy
  obtain ⟨n, hn⟩ := (hp.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨z n, ?_, fun g hg => congrArg Subtype.val (hz n g hg)⟩
  intro hv
  change ‖(z n : E) - x n‖ < 1 at hn
  rw [hv, zero_sub, norm_neg, hu] at hn
  exact lt_irrefl _ hn

/-- The intrinsic derived subgroup of N maps onto the ambient [N,N]. -/
theorem commutator_image (B : Subgroup Γ) :
    (⁅(⊤ : Subgroup B), (⊤ : Subgroup B)⁆).map B.subtype = ⁅B,B⁆ := by
  have ht : (⊤ : Subgroup B).map B.subtype = B := by
    ext x
    exact ⟨fun ⟨g,_,hg⟩ => hg ▸ g.property, fun hx => ⟨⟨x,hx⟩,Subgroup.mem_top _,rfl⟩⟩
  rw [Subgroup.map_commutator, ht]

end LinearTest.RelativeT
