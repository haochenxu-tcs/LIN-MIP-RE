import LinearTest.RelativeT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite integer certificates for Laplacian inequalities

Use a positive definite kernel averaged over symmetries, and form
integer squares. The numerical search only supplies candidate lists. -/
noncomputable section
namespace LinearTest.Kazhdan
open Finset
open scoped InnerProductSpace

variable {Γ E I : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem re_eq (z : ℂ) : RCLike.re z = z.re := rfl

def distance (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : E) (g : Γ) := ‖π g x - x‖^2

def kernel (d : Γ → ℝ) (g h : Γ) := d g + d h - d (g⁻¹*h)

theorem k_pair (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : E) (g h : Γ) :
    kernel (distance π x) g h = 2*(⟪π g x - x,π h x - x⟫_ℂ).re := by
  have ht := norm_sub_sq (𝕜 := ℂ) (π g x - x) (π h x - x)
  rw [sub_sub_sub_cancel_right,re_eq] at ht
  unfold kernel distance
  rw [← (π g).norm_map (π (g⁻¹*h) x - x),map_sub,← RelativeT.act_mul,
    mul_inv_cancel_left, norm_sub_rev (π h x) (π g x)]
  linarith only [ht]

def PSD (d : Γ → ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (v : J → Γ) (a : J → ℤ),
    0 ≤ ∑ i, ∑ j, ((a i * a j:ℤ):ℝ) * kernel d (v i) (v j)

theorem quad [Fintype I] (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : E)
    (v : I → Γ) (a : I → ℤ) :
    (∑ i, ∑ j, ((a i * a j:ℤ):ℝ) * kernel (distance π x) (v i) (v j)) =
      2 * ‖∑ i, ((a i:ℤ):ℂ) • (π (v i) x - x)‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),re_eq,sum_inner,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [inner_sum,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [k_pair,inner_smul_left,inner_smul_right]
  simp only [map_intCast,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Int.cast_mul]
  ring

theorem psd (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : E) : PSD (distance π x) := by
  intro J _ v a
  rw [quad]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

theorem psd_sum [Fintype I] (d : I → Γ → ℝ) (h : ∀ i, PSD (d i)) :
    PSD (fun g => ∑ i, d i g) := by
  intro J _ v a
  have e (g k : Γ) : kernel (fun w => ∑ i, d i w) g k =
      ∑ i, kernel (d i) g k := by rw [kernel,← sum_add_distrib,← sum_sub_distrib];rfl
  simp only [e,mul_sum]
  simp_rw [show ∀ (i : J), (∑ j : J, ∑ t : I,
    ((a i * a j:ℤ):ℝ) * kernel (d t) (v i) (v j)) =
    ∑ t : I, ∑ j : J, ((a i * a j:ℤ):ℝ) * kernel (d t) (v i) (v j) from
      fun _ => sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun t _ => h t _ v a

theorem Gram.nonneg {n r : ℕ} (d : Γ → ℝ) (h : PSD d) (w : Fin n → Γ)
    (a : Fin n → Fin r → ℤ) :
    0 ≤ ∑ i, ∑ j, ((∑ k, a i k * a j k : ℤ):ℝ) * kernel d (w i) (w j) := by
  simp only [Int.cast_sum,sum_mul]
  simp_rw [show ∀ i, (∑ j, ∑ k, ((a i k * a j k:ℤ):ℝ) * kernel d (w i) (w j)) =
      ∑ k, ∑ j, ((a i k * a j k:ℤ):ℝ) * kernel d (w i) (w j) from
      fun _ => sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun k _ => h _ w (fun i => a i k)

end LinearTest.Kazhdan
