import LinearTest.StarCore
import Mathlib.Tactic.LinearCombination

/-! # The real link operator of the mixed star

After two conditional averages, two distinct row coordinates give
independent uniform z-coordinates. Only the diagonal contributes positive
variance beyond the constant term. This proves the normalized spectral
estimate directly without characters.
-/
noncomputable section
namespace LinearTest.Star
open Finset
open scoped BigOperators Classical
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]

def walk (f : ZMod p → V → ℝ) (x u : V) := 𝔼 y, f y (u + y • x)

theorem reindex (f : W V p → ℝ) :
    (𝔼 w, f w) = 𝔼 x : V, 𝔼 u : V, 𝔼 y : ZMod p, f (x,y,u + y • x) := by
  rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro x _
  rw [← univ_product_univ,expect_product,expect_comm (f := fun u y => f (x,y,u+y • x))]
  apply expect_congr rfl
  intro y _
  exact (Fintype.expect_equiv (Equiv.addRight (y • x))
    (fun u => f (x,y,u + y • x)) (fun z => f (x,y,z)) (fun _ => rfl)).symm

theorem two_step (f : ZMod p → V → ℝ) (y b : ZMod p) :
    (𝔼 x : V, 𝔼 u : V, f y (u+y • x) * f b (u+b • x)) ≤
    (𝔼 z, f y z)*(𝔼 z, f b z) + (if b = y then (𝔼 z, (f y z)^2) else 0) := by
  have hx (x : V) : (𝔼 u : V, f y (u+y • x) * f b (u+b • x)) =
      𝔼 z, f y z * f b (z+(b-y) • x) := by
    refine Fintype.expect_equiv (Equiv.addRight (y • x)) _ _ fun u => ?_
    simp only [Equiv.coe_addRight,sub_smul]
    rw [show u + y • x + (b • x - y • x) = u + b • x by abel]
  simp_rw [hx]
  rw [expect_comm]
  by_cases he : b = y
  · subst b
    simp only [sub_self,zero_smul,add_zero,expect_const univ_nonempty,if_true,← pow_two]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [if_neg he,add_zero,expect_mul]
    apply le_of_eq
    apply expect_congr rfl
    intro z _
    rw [← mul_expect]
    congr 1
    exact Fintype.expect_equiv
      ((Equiv.smulRight (β := V) (sub_ne_zero.mpr he)).trans (Equiv.addLeft z))
      _ _ (fun _ => rfl)

theorem walk_norm (f : ZMod p → V → ℝ) :
    (𝔼 x : V, 𝔼 u : V, walk f x u ^ 2) ≤
      (𝔼 y, 𝔼 z, f y z)^2 + 1/(p:ℝ)*(𝔼 y, 𝔼 z, (f y z)^2) := by
  have ht := expect_le_expect (s := univ) (fun y _ => expect_le_expect (s := univ)
    (fun b _ => two_step f y b))
  have hi (y : ZMod p) :
      (𝔼 b, if b = y then (𝔼 z, (f y z)^2) else 0) = 1/(p:ℝ)*(𝔼 z, (f y z)^2) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [ZMod.card,sum_ite_eq',mem_univ,if_true]
    ring
  simp only [expect_add_distrib,hi,← mul_expect,← expect_mul,← pow_two] at ht
  apply le_trans _ ht
  rw [expect_comm (f := fun y b => 𝔼 x : V, 𝔼 u : V, f y (u+y • x) * f b (u+b • x))]
  have hs (b : ZMod p) :
      (𝔼 y, 𝔼 x : V, 𝔼 u : V, f y (u+y • x) * f b (u+b • x)) =
      (𝔼 x : V, 𝔼 u : V, walk f x u * f b (u+b • x)) := by
    rw [expect_comm]
    apply expect_congr rfl
    intro x _
    rw [expect_comm]
    simp only [← expect_mul,walk]
  simp_rw [hs]
  rw [expect_comm (f := fun b x => 𝔼 u : V, walk f x u * f b (u+b • x))]
  apply expect_le_expect
  intro x _
  rw [expect_comm (f := fun b u => walk f x u * f b (u+b • x))]
  simp only [← mul_expect,walk,pow_two,le_refl]


def OnRows (F : W V p → ℝ) := ∀ a w, F (row a w) = F w
def OnLines (F : W V p → ℝ) := ∀ b w, F (line b w) = F w

def project (F : W V p → ℝ) (w : W V p) :=
  walk (fun y z => F (0,y,z)) w.1 (w.2.2 - w.2.1 • w.1)

omit [Module (ZMod p) V] in
theorem row_avg {F : W V p → ℝ} (hF : OnRows F) :
    (𝔼 w, F w) = 𝔼 y, 𝔼 z, F (0,y,z) := by
  rw [← univ_product_univ,expect_product]
  have hr (x : V) (u : ZMod p × V) : F (x,u) = F (0,u) := by
    simpa [row] using hF x (0,u)
  simp only [hr,expect_const univ_nonempty]
  rw [← univ_product_univ,expect_product]

theorem spectral {F : W V p → ℝ} (hF : OnRows F) (h₀ : (𝔼 w, F w) = 0) :
    (𝔼 w, (project F w)^2) ≤ 1/(p:ℝ)*(𝔼 w, (F w)^2) := by
  rw [reindex]
  simp only [project,add_sub_cancel_right,expect_const univ_nonempty]
  have h := walk_norm (p := p) (V := V) (fun y z => F (0,y,z))
  rw [← row_avg hF,h₀,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  have hs : OnRows (fun w => F w ^ 2) := fun a w => by simp only [hF a w]
  rw [row_avg hs]
  exact h

theorem project_cross {F G : W V p → ℝ} (hF : OnRows F) (hG : OnLines G) :
    (𝔼 w, F w * G w) = 𝔼 w, project F w * G w := by
  have hg (x u : V) (y : ZMod p) : G (x,y,u+y • x) = G (x,0,u) := by
    simpa [line] using hG y (x,0,u)
  have hf (x u : V) (y : ZMod p) : F (x,y,u+y • x) = F (0,y,u+y • x) := by
    simpa [row] using hF x (0,y,u+y • x)
  rw [reindex,reindex (fun w => project F w * G w)]
  simp only [hg,hf,project,walk,add_sub_cancel_right,← expect_mul,expect_const univ_nonempty]

theorem centered_cross {γ : ℝ} (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2)
    {F G : W V p → ℝ} (hF : OnRows F) (hG : OnLines G) (h₀ : (𝔼 w, F w) = 0) :
    2*(𝔼 w, F w * G w) ≤ γ*((𝔼 w, (F w)^2) + (𝔼 w, (G w)^2)) := by
  rw [project_cross hF hG]
  have h := (spectral hF h₀).trans (mul_le_mul_of_nonneg_right hp
    (expect_nonneg (fun w _ => sq_nonneg (F w))))
  have hs : 0 ≤ 𝔼 w, (project F w - γ*G w)^2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,mul_pow,show ∀ a b : ℝ, 2*a*(γ*b) = (2*γ)*(a*b)
      from fun a b => by ring,expect_add_distrib,expect_sub_distrib,← mul_expect] at hs
  apply le_of_mul_le_mul_left _ hg
  linarith only [h,hs]

theorem upper {γ : ℝ} (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2)
    {F G : W V p → ℝ} (hF : OnRows F) (hG : OnLines G) :
    (𝔼 w, F w * G w) ≤ γ*((𝔼 w, (F w)^2) + (𝔼 w, (G w)^2))/2 +
      (1-γ)*(((𝔼 w, F w) + (𝔼 w, G w))/2)^2 := by
  let f := 𝔼 w, F w
  let g := 𝔼 w, G w
  have hF' : OnRows (fun w => F w - f) := fun a w => by simp only [hF a w]
  have hG' : OnLines (fun w => G w - g) := fun b w => by simp only [hG b w]
  have h := centered_cross hg hp hF' hG' (by
    rw [expect_sub_distrib,expect_const univ_nonempty,sub_self])
  have hs := mul_nonneg (show 0 ≤ 1+γ by linarith) (sq_nonneg (f-g))
  simp only [sub_sq,sub_mul,mul_sub,mul_assoc,expect_add_distrib,expect_sub_distrib,
    ← mul_expect,← expect_mul,expect_const univ_nonempty] at h
  unfold f g at h hs
  linarith only [h,hs]

end LinearTest.Star
