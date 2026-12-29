import LinearTest.StarSpectral
import LinearTest.StarCentral

/-! # The spectral estimate after puncturing (P §4, H5)

Every panel with positive surviving mass retains a 1−η fraction. Panels
with no survivors are allowed in arbitrary number. Extend a test by zero
at these panels, and average the missing fraction before estimating the
change of the first moment.
-/
noncomputable section
namespace LinearTest.Star
open Finset
open scoped BigOperators Classical

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [AddCommGroup I]

def Keeps (T : I → Ω → Ω) (m : Ω → ℝ) (η : ℝ) :=
  ∀ w, m w ≠ 0 → (𝔼 a, (1 - m (T a w))) ≤ η

variable {T : I → Ω → Ω} {m F : Ω → ℝ} {η : ℝ}

omit [Fintype Ω] [Nonempty Ω] in
theorem zero_extend
    (h₀ : ∀ w, T 0 w = w) (h₁ : ∀ a b w, T a (T b w) = T (a+b) w)
    (hk : Keeps T m η) (hF : ∀ a w, F (T a w) = F w) :
    ∃ G : Ω → ℝ, (∀ a w, G (T a w) = G w) ∧ (∀ w, m w ≠ 0 → G w = F w) ∧
      ∀ w, G w ≠ 0 → (𝔼 a, (1 - m (T a w))) ≤ η := by
  let live := fun w => ∃ a, m (T a w) ≠ 0
  have ha (b : I) (w : Ω) : live (T b w) ↔ live w := by
    constructor
    · rintro ⟨a,h⟩
      rw [h₁] at h
      exact ⟨_,h⟩
    · rintro ⟨a,h⟩
      exact ⟨a-b,by rw [h₁,sub_add_cancel]; exact h⟩
  refine ⟨fun w => if live w then F w else 0,fun b w => by simp only [ha,hF],?_,?_⟩
  · intro w hw
    exact if_pos (show live w from ⟨0,by rwa [h₀]⟩)
  · intro w hw
    have hl : live w := by
      by_contra h
      simp [h] at hw
    obtain ⟨b,hb⟩ := hl
    apply le_trans _ (hk (T b w) hb)
    apply le_of_eq
    symm
    exact Fintype.expect_equiv (Equiv.addRight b) _ _ fun a => by rw [h₁];rfl

omit [Nonempty Ω] in
theorem panel_avg (ht : ∀ a, Function.Bijective (T a))
    (hF : ∀ a w, F (T a w) = F w) (g : Ω → ℝ) :
    (𝔼 w, g w * F w) = 𝔼 w, (𝔼 a, g (T a w)) * F w := by
  simp only [expect_mul]
  rw [expect_comm (f := fun w a => g (T a w) * F w)]
  symm
  have ha (a : I) : (𝔼 w, g (T a w) * F w) = 𝔼 w, g w * F w := by
    refine Fintype.expect_equiv (Equiv.ofBijective _ (ht a)) _ _ fun w => ?_
    change _ = g (T a w) * F (T a w)
    rw [hF]
  simp only [ha,expect_const univ_nonempty]

theorem panel_moments (ht : ∀ a, Function.Bijective (T a))
    (hm : ∀ w, m w ≤ 1)
    (hF : ∀ a w, F (T a w) = F w)
    (hk : ∀ w, F w ≠ 0 → (𝔼 a, (1 - m (T a w))) ≤ η) :
    ((𝔼 w, F w) - (𝔼 w, m w * F w))^2 ≤ η^2 * (𝔼 w, (F w)^2) ∧
    (𝔼 w, (1-m w)*(F w)^2) ≤ η * (𝔼 w, (F w)^2) := by
  let d (w : Ω) := 𝔼 a, (1 - m (T a w))
  have hd (w : Ω) : 0 ≤ d w := expect_nonneg fun _ _ => sub_nonneg.mpr (hm _)
  constructor
  · rw [← expect_sub_distrib]
    simp_rw [← one_sub_mul]
    rw [panel_avg ht hF (fun w => 1-m w)]
    change (𝔼 w, d w * F w)^2 ≤ _
    let a := 𝔼 w, d w * F w
    have h : 0 ≤ 𝔼 w, (d w * F w - a)^2 :=
      expect_nonneg fun _ _ => sq_nonneg _
    have hb : (𝔼 w, (d w * F w)^2) ≤ η^2 * (𝔼 w, (F w)^2) := by
      rw [mul_expect]
      apply expect_le_expect
      intro w _
      by_cases hw : F w = 0
      · simp [hw]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd w) (hk w hw) _) (sq_nonneg _)
    simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
      expect_const univ_nonempty] at h
    unfold a at h
    linarith only [h,hb]
  · rw [panel_avg ht (F := fun w => F w ^ 2) (fun a w => by simp only [hF])
      (fun w => 1-m w),mul_expect]
    apply expect_le_expect
    intro w _
    by_cases hw : F w = 0
    · simp [hw]
    exact mul_le_mul_of_nonneg_right (hk w hw) (sq_nonneg _)


variable {γ : ℝ}

def beta (γ η : ℝ) := (γ+η+η^2)/(1-η)

theorem puncture_scalar {f g f' g' a b a' b' c c' : ℝ}
    (hg : 0 < γ) (he : 0 ≤ η) (he' : η < 1)
    (h : c ≤ γ*(a+b)/2 + (1-γ)*((f+g)/2)^2)
    (hf : (f-f')^2 ≤ η^2*a) (hj : (g-g')^2 ≤ η^2*b)
    (h₀ : f'+g' = 0)
    (ha : a-a' ≤ η*a) (hb : b-b' ≤ η*b)
    (hc : 2*(c'-c) ≤ (a-a')+(b-b')) :
    c' ≤ beta γ η * (a'+b') / 2 := by
  have hm : ((f+g)/2)^2 ≤ η^2*(a+b)/2 := by
    rw [show f+g = (f-f')+(g-g') by linarith only [h₀]]
    linarith only [hf,hj,sq_nonneg ((f-f')-(g-g'))]
  have h₁ : c' ≤ (γ+η+η^2)*(a+b)/2 := by
    linarith only [hm,h,ha,hb,hc,mul_nonneg hg.le (sq_nonneg ((f+g)/2))]
  apply h₁.trans
  have h₂ : (a+b)*(1-η) ≤ a'+b' := by linarith only [ha,hb]
  rw [beta,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [le_div_iff₀ (sub_pos.mpr he'),mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {M X Y : W V p → ℝ}

theorem punctured_zero (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2) (he : 0 ≤ η) (he' : η < 1)
    (hm : ∀ w, M w ≤ 1)
    (hX : OnRows X) (hY : OnLines Y)
    (hr : ∀ w, X w ≠ 0 → (𝔼 a, (1-M (row a w))) ≤ η)
    (hl : ∀ w, Y w ≠ 0 → (𝔼 b, (1-M (line b w))) ≤ η)
    (h₀ : (𝔼 w, M w * X w) + (𝔼 w, M w * Y w) = 0) :
    (𝔼 w, M w * (X w * Y w)) ≤ beta γ η * ((𝔼 w, M w * (X w)^2) +
      (𝔼 w, M w * (Y w)^2)) / 2 := by
  obtain ⟨hf,ha⟩ := panel_moments row_perm hm hX hr
  obtain ⟨hj,hb⟩ := panel_moments line_perm hm hY hl
  simp only [sub_mul,one_mul,expect_sub_distrib] at ha hb
  apply puncture_scalar hg he he' (upper hg hp hX hY) hf hj h₀ ha hb
  rw [← expect_sub_distrib,← expect_sub_distrib,← expect_sub_distrib,
    ← expect_add_distrib,mul_expect]
  apply expect_le_expect
  intro w _
  linarith only [mul_nonneg (sub_nonneg.mpr (hm w)) (sq_nonneg (X w + Y w))]

/-- The normalized upper link inequality, multiplied by the surviving mass.
    Tests are ordinary functions on the two original panel sets. -/
theorem punctured (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2) (he : 0 ≤ η) (he' : η < 1)
    (hm : ∀ w, M w ≤ 1) (hr : Keeps row M η) (hl : Keeps line M η)
    (hX : OnRows X) (hY : OnLines Y)
    (h₀ : (𝔼 w, M w * (X w + Y w)) = 0) :
    (𝔼 w, M w * (X w * Y w)) ≤ beta γ η * (𝔼 w, M w * ((X w)^2+(Y w)^2)) / 2 := by
  obtain ⟨U,hu,hu',hru⟩ := zero_extend (T := row) (fun w => by simp [row])
    (fun a b w => by simp [row]; abel) hr hX
  obtain ⟨D,hd,hd',hld⟩ := zero_extend (T := line) (fun w => by simp [line])
    (fun a b w => by simp [line,add_smul]; constructor <;> abel) hl hY
  have heq (f : ℝ → ℝ → ℝ) :
      (𝔼 w, M w * f (U w) (D w)) = 𝔼 w, M w * f (X w) (Y w) := by
    apply expect_congr rfl
    intro w _
    by_cases hw : M w = 0
    · simp [hw]
    rw [hu' w hw,hd' w hw]
  rw [← heq (fun x y => x+y)] at h₀
  rw [← heq (fun x y => x*y),← heq (fun x y => x^2+y^2)]
  simp only [mul_add,expect_add_distrib] at h₀
  simp only [mul_add,expect_add_distrib]
  rw [← mul_add]
  exact punctured_zero hg hp he he' hm hu hd hru hld h₀

end LinearTest.Star
