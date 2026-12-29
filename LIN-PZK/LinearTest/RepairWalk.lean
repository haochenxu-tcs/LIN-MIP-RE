import LinearTest.RepairMixing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The component walk bound from the local upper gaps

This finite version of the spectral step works directly with the
flag counting measure. The image of 1-M contains every centered
function, by invertibility of 1-M plus the projection onto constants.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset
open scoped Classical BigOperators
variable {F V E T : Type} [Fintype F] (G : Flags F V E T)
variable {β : ℝ}

def Connected : Prop :=
  ∀ f : V → ℝ, (∀ i, f (G.base i) = f (G.head i)) → ∀ v w, f v = f w

def M : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f v := G.avg v (fun i => f (G.head i))
  map_add' f g := by ext v; simp [avg,expect_add_distrib]
  map_smul' a f := by ext v; simp [avg,mul_expect]

def mean : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 i, f (G.base i)
  map_add' f g := by simp [expect_add_distrib]
  map_smul' a f := by simp [mul_expect]

def ip (f g : V → ℝ) := 𝔼 i, f (G.base i) * g (G.base i)

theorem ip_sub_left (f g h : V → ℝ) : G.ip (f-g) h = G.ip f h - G.ip g h := by
  simp [ip,sub_mul,expect_sub_distrib]

theorem ip_sub_right (f g h : V → ℝ) : G.ip f (g-h) = G.ip f g - G.ip f h := by
  simp [ip,mul_sub,expect_sub_distrib]

theorem ip_smul_left (a : ℝ) (f g : V → ℝ) : G.ip (a • f) g = a * G.ip f g := by
  simp [ip,mul_expect,mul_assoc]

theorem ip_smul_right (a : ℝ) (f g : V → ℝ) : G.ip f (a • g) = a * G.ip f g := by
  simp [ip,mul_expect,mul_left_comm]

theorem ip_symm (f g : V → ℝ) : G.ip f g = G.ip g f := by simp [ip,mul_comm]

variable [Fintype V]

theorem ip_M (f g : V → ℝ) : G.ip f (G.M g) = 𝔼 i, f (G.base i) * g (G.head i) := by
  unfold ip
  rw [← G.tower_base (fun v => f v * G.M g v)]
  exact G.tower_mul f (fun i => g (G.head i))

theorem selfadjoint (f g : V → ℝ) : G.ip f (G.M g) = G.ip (G.M f) g := by
  rw [G.ip_M, G.ip_symm _ g, G.ip_M]
  apply Fintype.expect_equiv G.swap
  intro i
  rw [G.head_swap,mul_comm]
  rfl

theorem mean_M (f : V → ℝ) : G.mean (G.M f) = G.mean f := by
  have hu : G.mean (G.M f) = G.ip 1 (G.M f) := by simp [ip, mean]
  rw [hu]
  rw [G.ip_M]
  simp only [Pi.one_apply,one_mul,head,G.swap_expect (fun i => f (G.base i))]
  rfl

theorem dirichlet (f : V → ℝ) :
    G.ip f f - G.ip f (G.M f) = (𝔼 i, (f (G.base i) - f (G.head i))^2)/2 := by
  have h : (𝔼 i, (f (G.head i))^2) = 𝔼 i, (f (G.base i))^2 :=
    G.swap_expect (fun i => (f (G.base i))^2)
  rw [G.ip_M]
  simp only [ip,sub_sq,expect_add_distrib,expect_sub_distrib,h,mul_assoc,← mul_expect,← pow_two]
  ring

theorem nonneg (f : V → ℝ) : 0 ≤ G.ip f f - G.ip f (G.M f) := by
  rw [G.dirichlet]
  exact div_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem pre_gap (hu : G.Upper β) (f : V → ℝ) :
    G.ip f (G.M f) ≤ β * G.ip f f + (1-β) * G.ip (G.M f) (G.M f) := by
  let b := fun i => f (G.head i)
  have hp : G.Panel b := fun _ _ he => congrArg f (G.head_edge he)
  have h := sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left (hu v b hp) (G.μ_nn v))
  simp only [mul_add,mul_left_comm (G.μ _) β,mul_left_comm (G.μ _) (1-β),
    sum_add_distrib,← mul_sum,G.tower] at h
  have h1 : (𝔼 i, b i * b (G.flip i)) = G.ip f (G.M f) := by
    rw [G.ip_M]
    apply Fintype.expect_equiv (G.swap.trans G.flip)
    intro i
    simp only [b,head,G.head_third,G.base_flip,Equiv.trans_apply]
  have h2 : (𝔼 i, (b i)^2) = G.ip f f := by
    unfold ip
    simp only [← pow_two]
    exact G.swap_expect (fun i => (f (G.base i))^2)
  have h3 : (∑ v, G.μ v * (G.avg v b)^2) = G.ip (G.M f) (G.M f) := by
    rw [G.tower_base (fun v => (G.avg v b)^2)]
    simp only [ip,pow_two]
    rfl
  rwa [h1,h2,h3] at h

variable [Nonempty F]

omit [Fintype V] in
theorem mean_const (a : ℝ) : G.mean (fun _ => a) = a := Fintype.expect_const a

theorem range (hc : G.Connected) (f : V → ℝ) (hf : G.mean f = 0) :
    ∃ y, f = y - G.M y := by
  let P : (V → ℝ) →ₗ[ℝ] (V → ℝ) := LinearMap.pi (fun _ => G.mean)
  let D := 1 - G.M + P
  have he (y : V → ℝ) : D y = y - G.M y + (fun _ => G.mean y) := rfl
  have hm (y : V → ℝ) : G.mean (D y) = G.mean y := by
    rw [he,map_add,map_sub,G.mean_M,G.mean_const]; ring
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have hmy : G.mean y = 0 := by rw [← hm,hy,map_zero]
    rw [he,hmy,show (fun _ : V => (0:ℝ)) = 0 by rfl,add_zero] at hy
    have hz := G.dirichlet y
    rw [← G.ip_sub_right,hy] at hz
    have hz' : (∑ i, (y (G.base i) - y (G.head i))^2) = 0 := by
      have hn : G.ip y 0 = 0 := by simp [ip]
      rw [hn,Fintype.expect_eq_sum_div_card,eq_comm,div_eq_zero_iff,div_eq_zero_iff] at hz
      simpa using hz
    have hall : ∀ i, y (G.base i) = y (G.head i) := by
      intro i
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
        (fun _ _ => sq_nonneg _)).mp hz' i (mem_univ _)))
    ext v
    have hh : (fun _ => y v) = y := funext (hc y hall v)
    change y v = 0
    rw [← G.mean_const (y v),hh,hmy]
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp hi) f
  have hmy : G.mean y = 0 := by rw [← hm,hy,hf]
  exact ⟨y,by simpa only [he,hmy, show (fun _ : V => (0:ℝ)) = 0 by rfl,add_zero] using hy.symm⟩


omit [Nonempty F] in
theorem gap_ran (hu : G.Upper β) (hb : β < 1/2) (x : V → ℝ) :
    G.ip (x-G.M x) (G.M (x-G.M x)) ≤ β/(1-β) * G.ip (x-G.M x) (x-G.M x) := by
  let c := 1 - β/(1-β)
  let D := 1 - G.M
  have he (y : V → ℝ) : D y = y - G.M y := rfl
  have hp : 0 < 1-β := by linarith
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hm (y : V → ℝ) : 0 ≤ G.ip y (D y) := by
    rw [he,G.ip_sub_right]
    exact G.nonneg y
  have hs (y z : V → ℝ) : G.ip y (D z) = G.ip (D y) z := by
    rw [he,he,G.ip_sub_left,G.ip_sub_right,G.selfadjoint]
  have hx : c * G.ip x (D x) ≤ G.ip (D x) (D x) := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,show (1-β)*c = 1 - 2*β by unfold c;rw [mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']; ring]
    simp only [he,G.ip_sub_left,G.ip_sub_right,← G.selfadjoint]
    rw [G.selfadjoint x (G.M x)]
    linarith only [G.pre_gap hu x]
  have hD : c * G.ip (D x) (D x) ≤ G.ip (D x) (D (D x)) := by
    have h := hm (c • x - D x)
    rw [map_sub,map_smul,G.ip_sub_left,G.ip_sub_right,G.ip_sub_right,G.ip_smul_left,
      G.ip_smul_left,G.ip_smul_right,G.ip_smul_right,hs x (D x)] at h
    linarith only [h,mul_le_mul_of_nonneg_left hx hc.le]
  rw [he (D x),G.ip_sub_right] at hD
  change G.ip (D x) (G.M (D x)) ≤ β / (1-β) * G.ip (D x) (D x)
  unfold c at hD
  linarith

theorem walk (hu : G.Upper β) (hb₀ : 0 ≤ β) (hb : β < 1/2) (hc : G.Connected) :
    G.Walk (β / (1-β)) := by
  intro f
  let a := G.mean f
  have ha : (𝔼 i, f (G.base i)) = a := rfl
  have hb' : (𝔼 i, f (G.head i)) = a := G.swap_expect (fun i => f (G.base i))
  let g := f - fun _ => a
  have hg : G.mean g = 0 := by
    rw [show g = f - fun _ => a from rfl,map_sub,G.mean_const]
    exact sub_self _
  obtain ⟨y,hy⟩ := G.range hc g hg
  have h := G.gap_ran hu hb y
  rw [← hy,G.ip_M] at h
  have hL : (𝔼 i, g (G.base i) * g (G.head i)) =
      (𝔼 i, f (G.base i) * f (G.head i)) - a^2 := by
    simp only [g,Pi.sub_apply,sub_mul,mul_sub,expect_sub_distrib,← expect_mul,
      ← mul_expect,ha,hb',Fintype.expect_const]
    ring
  have hR : G.ip g g = (𝔼 i, (f (G.base i))^2) - a^2 := by
    simp only [ip,g,Pi.sub_apply,← pow_two,sub_sq,expect_add_distrib,expect_sub_distrib,
      ← expect_mul,← mul_expect,ha,Fintype.expect_const]
    ring
  rw [hL,hR] at h
  rw [ha]
  have hp := mul_nonneg (div_nonneg hb₀ (show 0 ≤ 1-β by linarith)) (sq_nonneg a)
  linarith only [h,hp]

end LinearTest.Repair.Flags
