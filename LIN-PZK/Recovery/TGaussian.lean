import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-! # Positivity of Gaussian kernels on Hilbert spaces

For a finite list, the real span gives a finite sum of rank-one forms.
The expansion into powers is used only on that finite list. -/
noncomputable section
namespace LinearTest.Kazhdan.Cover
open Finset Filter
open scoped Topology InnerProductSpace

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Pos (K : A → A → ℝ) : Prop :=
  ∀ (s : Finset A) (c : A → ℝ), 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * K i j

theorem Pos.diagonal {K : A → A → ℝ} (h : Pos K) (f : A → ℝ) :
    Pos (fun i j => f i * f j * K i j) := by
  intro s c
  refine (h s (fun i => c i * f i)).trans_eq ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem Pos.schur {K : A → A → ℝ} (h : Pos K) (v : A → E) :
    Pos (fun i j => ⟪v i,v j⟫_ℝ * K i j) := by
  classical
  intro s c
  let V := Submodule.span ℝ (v '' (s:Set A))
  haveI : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image v)
  let b := stdOrthonormalBasis ℝ V
  let f := fun t i => ⟪(b t : E),v i⟫_ℝ
  have eq (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      ⟪v i,v j⟫_ℝ = ∑ t, f t i * f t j := by
    let x : V := ⟨v i,Submodule.subset_span (Set.mem_image_of_mem v hi)⟩
    let y : V := ⟨v j,Submodule.subset_span (Set.mem_image_of_mem v hj)⟩
    change ⟪x,y⟫_ℝ = _
    rw [← b.sum_inner_mul_inner x y]
    refine sum_congr rfl fun t _ => ?_
    rw [real_inner_comm (b t) x]
    rfl
  refine (sum_nonneg (s := univ) (fun t _ => h.diagonal (f t) s c)).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  dsimp only
  rw [eq i hi j hj,sum_mul,mul_sum]

theorem Pos.weight {K : A → A → ℝ} (h : Pos K) {a : ℝ} (ha : 0 ≤ a) :
    Pos (fun i j => a * K i j) := by
  intro s c
  refine (mul_nonneg ha (h s c)).trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem Pos.exp {K : A → A → ℝ} (h : ∀ n : ℕ, Pos (fun i j => (K i j)^n)) :
    Pos (fun i j => Real.exp (K i j)) := by
  intro s c
  have ht (i j : A) : Tendsto (fun m => ∑ n ∈ range m,
      ((n.factorial : ℝ)⁻¹ * (K i j)^n)) atTop (𝓝 (Real.exp (K i j))) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (K i j)).tendsto_sum_nat
  refine ge_of_tendsto (tendsto_finset_sum s fun i _ => tendsto_finset_sum s fun j _ =>
    (ht i j).const_mul (c i * c j)) (Eventually.of_forall fun m => ?_)
  refine (sum_nonneg (s := range m) (fun n _ =>
    ((h n).weight (a := (n.factorial : ℝ)⁻¹) (by positivity)) s c)).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (mul_sum ..).symm

def gaussian (v : A → E) (t : ℝ) (i j : A) := Real.exp (-(t * ‖v i - v j‖^2))

theorem gaussian_pos (v : A → E) (t : ℝ) (ht : 0 ≤ t) : Pos (gaussian v t) := by
  let K := fun i j => (2*t) * ⟪v i,v j⟫_ℝ
  have h : ∀ n : ℕ, Pos (fun i j => (K i j)^n) := by
    intro n
    induction n with
    | zero =>
      intro s c
      simp only [pow_zero,mul_one,← mul_sum,← sum_mul]
      exact mul_self_nonneg _
    | succ n ih =>
      simp only [pow_succ']
      have eq (i j : A) : K i j * (K i j)^n = (2*t)*(⟪v i,v j⟫_ℝ*(K i j)^n) :=
        mul_assoc _ _ _
      simp only [eq]
      exact (ih.schur v).weight (a := 2*t) (by positivity)
  have he : gaussian v t = fun i j =>
      Real.exp (-(t*‖v i‖^2)) * Real.exp (-(t*‖v j‖^2)) * Real.exp (K i j) := by
    funext i j
    rw [gaussian,norm_sub_sq_real,← Real.exp_add,← Real.exp_add]
    unfold K
    congr 1
    ring
  rw [he]
  exact (Pos.exp h).diagonal _

end LinearTest.Kazhdan.Cover
