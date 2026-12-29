import Recovery.TAnalytic
import Recovery.TGram

/-! # Normalized witnesses to failure of property (T) -/
noncomputable section
namespace LinearTest.Kazhdan.Cover
open RelativeT Smooth Finset
open scoped InnerProductSpace

variable {G I E : Type} [Group G] [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem scale (V : I → E ≃ₗᵢ[ℂ] E) (c : ℂ) (x : E) :
    power V (c • x) = ‖c‖^2 * power V x := by
  simp only [power,map_smul,← smul_sub,norm_smul,mul_pow,mul_sum]

theorem normalize (V : I → E ≃ₗᵢ[ℂ] E) (x : E) (a : ℝ) (ha : 0 < a)
    (hx : a^2 * ‖lap V x‖^2 < power V x) :
    ∃ y : E, power V y = 1 ∧ ‖lap V y‖ ≤ 1/a := by
  let c := Real.sqrt (power V x)
  have hp := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hx
  have hc : 0 < c := Real.sqrt_pos.mpr hp
  let y := (c:ℂ)⁻¹ • x
  have hy : (c:ℂ) • y = x := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne') x
  have hnorm : ‖(c:ℂ)‖^2 = power V x := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hp.le]
  have hv := scale V (c:ℂ) y
  rw [hy,hnorm] at hv
  refine ⟨y, mul_left_cancel₀ hp.ne' (hv.symm.trans (mul_one _).symm),?_⟩
  have hm : lap V x = (c:ℂ) • lap V y := by
    change operator V x = _ • operator V y
    rw [← map_smul,hy]
  rw [hm,norm_smul,mul_pow,hnorm,mul_left_comm] at hx
  have hh : a^2 * ‖lap V y‖^2 < 1 := by
    exact lt_of_mul_lt_mul_left (hx.trans_eq (mul_one _).symm) hp.le
  rw [← mul_pow] at hh
  rw [le_div_iff₀ ha,mul_comm]
  nlinarith

theorem failure (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (h : ¬ Property G ⊤) (n : ℕ) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
      (π : G →* (F ≃ₗᵢ[ℂ] F)) (x : F),
      power (π ∘ s) x = 1 ∧ ‖lap (π ∘ s) x‖ ≤ 1 / ((n:ℝ)+1) := by
  have hn : ¬ ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (π : G →* (F ≃ₗᵢ[ℂ] F)) (x : F),
      power (π ∘ s) x ≤ ((n:ℝ)+1)^2 * ‖lap (π ∘ s) x‖^2 :=
    fun hb => h (property s hs _ (by positivity) hb)
  push_neg at hn
  obtain ⟨F,nF,iF,_,π,x,hx⟩ := hn
  exact ⟨F,nF,iF,π,normalize _ x _ (by positivity) hx⟩

def growth (s : I → G) (d : G → ℝ) (w : G) :=
  ∑ i, (d (w*s i) + d (w*(s i)⁻¹) - 2*d w)

theorem growth_formula (s : I → G) (π : G →* (E ≃ₗᵢ[ℂ] E)) (x : E) (w : G) :
    growth s (distance π x) w =
      2 * power (π ∘ s) x + 2 * (⟪lap (π ∘ s) x, π (w⁻¹) x - x⟫_ℂ).re := by
  have inv (g : G) : distance π x (g⁻¹) = distance π x g := by
    unfold distance
    rw [← (π g).norm_map (π (g⁻¹) x-x),map_sub,← act_mul,mul_inv_cancel,map_one]
    exact congrArg (· ^ 2) (norm_sub_rev x (π g x))
  rw [growth,power,lap,sum_inner,Complex.re_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have eq (g : G) := k_pair π x (w⁻¹) g
  have h1 := eq (s i)
  have h2 := eq ((s i)⁻¹)
  rw [kernel,inv_inv,inv w] at h1 h2
  rw [inv (s i)] at h2
  rw [← inner_conj_symm,Complex.conj_re] at h1 h2
  have he : (π (s i)).symm (π (s i) x - x) = -(π ((s i)⁻¹) x - x) := by
    rw [map_sub,LinearIsometryEquiv.symm_apply_apply,map_inv,neg_sub]
    rfl
  simp only [Function.comp_apply,he,inner_sub_left,inner_neg_left,Complex.sub_re,Complex.neg_re]
  simp only [inner_sub_left,Complex.sub_re] at h1 h2
  unfold distance at *
  linarith only [h1,h2]

end LinearTest.Kazhdan.Cover
