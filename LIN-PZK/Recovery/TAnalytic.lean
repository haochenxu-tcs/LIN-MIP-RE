import LinearTest.SmoothGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a Laplacian inequality on the whole space to property (T)

The argument uses the dense range of the positive Laplacian when
there are no nonzero invariant vectors. No spectral theorem is needed. -/
noncomputable section
namespace LinearTest.Kazhdan
open RelativeT Smooth Filter Finset
open scoped Topology InnerProductSpace

variable {Γ I E : Type} [Group Γ] [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : I → E ≃ₗᵢ[ℂ] E)

theorem real_eq (z : ℂ) : RCLike.re z = z.re := rfl

def power (x : E) : ℝ := ∑ i, ‖V i x - x‖ ^ 2

theorem power_eq (x : E) : power V x = (⟪lap V x,x⟫_ℂ).re := by
  rw [lap_pair,Complex.re_sum]
  exact sum_congr rfl fun i _ => norm_sq_eq_re_inner (𝕜 := ℂ) _

theorem power_pair (x y : E) (C : ℝ) :
    2 * C * (⟪lap V x,y⟫_ℂ).re ≤ power V x + C^2 * power V y := by
  rw [lap_pair,Complex.re_sum,power,power,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let a := V i x - x
  let b := V i y - y
  have h := sq_nonneg ‖a - (C:ℂ) • b‖
  rw [norm_sub_sq (𝕜 := ℂ),real_eq,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at h
  change 2*C*(⟪a,b⟫_ℂ).re ≤ ‖a‖^2 + C^2 * ‖b‖^2
  linarith only [h]

theorem on_range (C : ℝ) (hc : 0 < C) (h : ∀ x, power V x ≤ C * ‖lap V x‖^2)
    (x : E) : ‖lap V x‖^2 ≤ C * power V (lap V x) := by
  have hh := power_pair V x (lap V x) C
  rw [← real_eq,← norm_sq_eq_re_inner] at hh
  apply le_of_mul_le_mul_left _ hc
  linarith only [hh,h x]

theorem trivial_perp (s : I → Γ) (hs : Subgroup.closure (Set.range s) = ⊤)
    (π : Γ →* (E ≃ₗᵢ[ℂ] E))
    (hn : ∀ v : E, (∀ g ∈ (⊤ : Subgroup Γ), π g v = v) → v = 0)
    (z : E) (hz : z ∈ (LinearMap.range (operator (π ∘ s)))ᗮ) : z = 0 := by
  have h0 : ⟪lap (π ∘ s) z,z⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hz _ ⟨z,rfl⟩
  have he : power (π ∘ s) z = 0 := by rw [power_eq,h0,Complex.zero_re]
  apply hn
  rw [← hs]
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he i (mem_univ i))))
  | one => rw [map_one]; rfl
  | mul a b _ _ ha hb => rw [act_mul,hb,ha]
  | inv a _ ha =>
    apply (π a).injective
    rw [← act_mul,mul_inv_cancel,map_one,ha]
    rfl

theorem property (s : I → Γ) (hs : Subgroup.closure (Set.range s) = ⊤)
    (C : ℝ) (hc : 0 < C)
    (h : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (ρ : Γ →* (F ≃ₗᵢ[ℂ] F)) (x : F),
      power (ρ ∘ s) x ≤ C * ‖lap (ρ ∘ s) x‖^2) :
    RelativeT.Property Γ ⊤ := by
  intro F _ _ _ π x hu ha
  by_contra! hn
  let W := π ∘ s
  have zero (v : F) (hv : ∀ g ∈ (⊤ : Subgroup Γ), π g v = v) : v = 0 := by
    by_contra hne
    exact (hn v hne).elim fun g hg => hg.2 (hv _ hg.1)
  have dense (z : F) : z ∈ closure (LinearMap.range (operator W) : Set F) := by
    change z ∈ (LinearMap.range (operator W)).topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
    intro y hy
    rw [trivial_perp s hs π zero y hy, inner_zero_right]
  have all_bound (z : F) : ‖z‖^2 ≤ C * power W z := by
    refine (closure_minimal (t := {v : F | ‖v‖^2 ≤ C * power W v}) ?_ ?_ (dense z))
    · rintro _ ⟨v,rfl⟩
      exact on_range W C hc (h F π) v
    · apply isClosed_le (by fun_prop)
      unfold power
      fun_prop
  have tend : Tendsto (fun n => C * power W (x n)) atTop (𝓝 0) := by
    have hi (i : I) := (ha (s i)).pow 2
    simpa only [power,W,Function.comp_apply,zero_pow (by decide : (2:ℕ) ≠ 0),
        sum_const_zero,mul_zero] using
      (tendsto_finset_sum univ (fun i _ => hi i)).const_mul C
  obtain ⟨n,hn'⟩ := (tend.eventually_lt_const (by norm_num : (0:ℝ) < 1)).exists
  have hb := all_bound (x n)
  rw [hu,one_pow] at hb
  exact (not_lt_of_ge hb) hn'

end LinearTest.Kazhdan
