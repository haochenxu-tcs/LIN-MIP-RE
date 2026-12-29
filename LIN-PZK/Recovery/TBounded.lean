import Recovery.TGaussian
import LinearTest.SmoothHilbert
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # GNS construction for a real positive definite kernel -/
noncomputable section
namespace LinearTest.Kazhdan.Cover
open Finset Filter UniformSpace
open scoped InnerProductSpace ComplexConjugate

structure Kernel (G : Type) [Group G] where
  K : G → G → ℝ
  pos : Pos K
  symm : ∀ i j, K i j = K j i
  diag : ∀ i, K i i = 1
  inv : ∀ a i j, K (a*i) (a*j) = K i j

namespace Kernel
variable {G : Type} [Group G] (k : Kernel G)

theorem real_eq (z : ℂ) : RCLike.re z = z.re := rfl

def pair (x y : G →₀ ℂ) := x.sum fun i a => y.sum fun j b =>
  conj a * b * (k.K i j : ℂ)

theorem pair_star (x y : G →₀ ℂ) : conj (k.pair y x) = k.pair x y := by
  simp only [pair,Finsupp.sum,map_sum,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [k.symm j i,mul_comm (y j)]

theorem pair_pos (x : G →₀ ℂ) : 0 ≤ (k.pair x x).re := by
  refine (add_nonneg (k.pos x.support (fun i => (x i).re))
    (k.pos x.support (fun i => (x i).im))).trans_eq ?_
  simp only [pair,Finsupp.sum,Complex.re_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im]
  ring

theorem pair_add (x y z : G →₀ ℂ) : k.pair (x+y) z = k.pair x z + k.pair y z := by
  unfold pair
  rw [Finsupp.sum_add_index']
  · intro i
    simp
  · intro i a b
    simp only [Finsupp.sum,map_add,add_mul,sum_add_distrib]

theorem pair_add' (x y z : G →₀ ℂ) : k.pair z (x+y) = k.pair z x + k.pair z y := by
  rw [← k.pair_star z (x+y),k.pair_add,map_add,k.pair_star,k.pair_star]

theorem pair_smul (x y : G →₀ ℂ) (c : ℂ) :
    k.pair (c • x) y = conj c * k.pair x y := by
  unfold pair
  rw [Finsupp.sum_smul_index (by intro; simp)]
  simp only [Finsupp.sum,map_mul,mul_sum,mul_assoc]

theorem pair_single (a b : G) (x y : ℂ) :
    k.pair (Finsupp.single a x) (Finsupp.single b y) = conj x*y*k.K a b := by
  rw [pair,Finsupp.sum_single_index,Finsupp.sum_single_index] <;> simp

def shift (g : G) : (G →₀ ℂ) ≃ₗ[ℂ] (G →₀ ℂ) := Finsupp.domLCongr (Equiv.mulLeft g)

theorem shift_single (g a : G) (c : ℂ) :
    shift g (Finsupp.single a c) = Finsupp.single (g*a) c :=
  Finsupp.domLCongr_single _ _ _

theorem shift_pair (g : G) (x y : G →₀ ℂ) :
    k.pair (shift g x) (shift g y) = k.pair x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [pair]
  | add x y hx hy => rw [map_add,pair_add,hx,hy,pair_add]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [pair]
    | add x y hx hy => rw [map_add,pair_add',hx,hy,pair_add']
    | single j b => rw [shift_single,shift_single,pair_single,pair_single,k.inv]

def V (_k : Kernel G) := G →₀ ℂ

instance : AddCommGroup k.V := inferInstanceAs (AddCommGroup (G →₀ ℂ))
instance : Module ℂ k.V := inferInstanceAs (Module ℂ (G →₀ ℂ))

instance core : PreInnerProductSpace.Core ℂ k.V where
  inner := k.pair
  conj_inner_symm := k.pair_star
  re_inner_nonneg := k.pair_pos
  add_left := k.pair_add
  smul_left := k.pair_smul

instance sg : SeminormedAddCommGroup k.V :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance ips : InnerProductSpace ℂ k.V :=
  letI : NormedSpace ℂ k.V := InnerProductSpace.Core.toSeminormedSpace
  { core k with norm_sq_eq_re_inner := fun x =>
      Real.sq_sqrt ((core k).re_inner_nonneg x) }

instance (priority := high) us : UniformSpace k.V := (sg k).toUniformSpace
instance (priority := high) ts : TopologicalSpace k.V := (sg k).toUniformSpace.toTopologicalSpace
abbrev H := Completion k.V

def action (g : G) : k.V →ₗᵢ[ℂ] k.V where
  toFun := shift g
  map_add' := map_add (shift g)
  map_smul' := map_smul (shift g)
  norm_map' x := by
    change Real.sqrt (k.pair (shift g x) (shift g x)).re = Real.sqrt (k.pair x x).re
    rw [shift_pair]

theorem action_mul (g h : G) (x : k.V) : k.action (g*h) x = k.action g (k.action h x) := by
  change shift (g*h) (x : G →₀ ℂ) = shift g (shift h x)
  change G →₀ ℂ at x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single i a => rw [shift_single,shift_single,shift_single,mul_assoc]

theorem action_one (x : k.V) : k.action 1 x = x := by
  change shift (1:G) (x : G →₀ ℂ) = x
  change G →₀ ℂ at x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy]
  | single i a => rw [shift_single,one_mul]

def run (g : G) := Smooth.extend (k.action g)

theorem run_apply (g : G) (x : k.V) : k.run g x = (k.action g x : k.H) :=
  Completion.map_coe (k.action g).isometry.uniformContinuous _

theorem run_one (x : k.H) : k.run 1 x = x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (k.run 1).continuous continuous_id
  | ih x => rw [run_apply,action_one]

theorem run_mul (g h : G) (x : k.H) : k.run (g*h) x = k.run g (k.run h x) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (k.run _).continuous ((k.run _).continuous.comp (k.run _).continuous)
  | ih x => rw [run_apply,run_apply,run_apply,action_mul]

def representation : G →* (k.H ≃ₗᵢ[ℂ] k.H) where
  toFun g := {
    toFun := k.run g
    invFun := k.run g⁻¹
    left_inv x := by rw [← run_mul,inv_mul_cancel,run_one]
    right_inv x := by rw [← run_mul,mul_inv_cancel,run_one]
    map_add' := map_add (k.run g)
    map_smul' := map_smul (k.run g)
    norm_map' := (k.run g).norm_map }
  map_one' := LinearIsometryEquiv.ext (k.run_one)
  map_mul' g h := LinearIsometryEquiv.ext (k.run_mul g h)

def δ (a : G) : k.V := Finsupp.single a 1

theorem δ_inner (a b : G) : ⟪k.δ a,k.δ b⟫_ℂ = (k.K a b : ℂ) := by
  change k.pair (Finsupp.single a 1) (Finsupp.single b 1) = _
  simp [pair_single]

theorem δ_norm (a : G) : ‖k.δ a‖^2 = 1 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),real_eq,δ_inner,k.diag,Complex.ofReal_re]

def base : k.H := k.δ 1

theorem norm_rep (g : G) :
    ‖k.representation g k.base - k.base‖^2 = 2 - 2 * k.K g 1 := by
  change ‖k.run g (k.δ 1) - (k.δ 1 : k.H)‖^2 = _
  have h : k.action g (k.δ 1) = k.δ g := by
    change shift g (Finsupp.single 1 1) = Finsupp.single g 1
    rw [shift_single,mul_one]
  rw [run_apply,h,← Completion.coe_sub,Completion.norm_coe,norm_sub_sq (𝕜 := ℂ),real_eq,
    δ_norm,δ_norm,δ_inner,Complex.ofReal_re]
  ring

end Kernel
end LinearTest.Kazhdan.Cover

end

/-! # A property (T) group has no unbounded Hilbert orbit

Use the Gaussian kernels with parameters tending to zero. The uniform
displacement conclusion is for the group element varying with the
parameter, so it needs no prescribed rate of convergence. -/
noncomputable section
namespace LinearTest.Kazhdan.Cover
open Finset Filter
open scoped Topology InnerProductSpace

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (v : G → E) (h : ∀ a g k, ‖v (a*g) - v (a*k)‖ = ‖v g - v k‖)

def gauss (n : ℕ) : Kernel G where
  K := gaussian v (1 / ((n:ℝ)+1))
  pos := gaussian_pos _ _ (by positivity)
  symm g k := by rw [gaussian,gaussian,norm_sub_rev]
  diag g := by simp [gaussian]
  inv a g k := by rw [gaussian,gaussian,h]

include h in
theorem bounded [Countable G] (ht : RelativeT.Property G ⊤) :
    ∃ B : ℝ, ∀ g, ‖v g - v 1‖^2 ≤ B := by
  let K (n : ℕ) := gauss v h n
  have hi (g : G) : Tendsto (fun n => ‖(K n).representation g (K n).base - (K n).base‖)
      atTop (𝓝 0) := by
    have ht' := ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (‖v g-v 1‖^2)).neg.rexp)
    have hx := ((tendsto_const_nhds (x := (2:ℝ))).sub (ht'.const_mul 2)).sqrt
    simp only [zero_mul,neg_zero,Real.exp_zero,mul_one,sub_self,Real.sqrt_zero] at hx
    refine hx.congr (fun n => ?_)
    rw [← Real.sqrt_sq (norm_nonneg ((K n).representation g (K n).base - (K n).base)),
      Kernel.norm_rep]
    rfl
  obtain ⟨n,hn⟩ := (UniformT.eventually_all ht (fun n => (K n).representation)
    (fun n => (K n).base) hi (by norm_num : (0:ℝ) < 1)).exists
  refine ⟨(n:ℝ)+1,fun g => ?_⟩
  have hd := pow_lt_pow_left₀ (hn g (Subgroup.mem_top _)) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Kernel.norm_rep,one_pow] at hd
  let z := 1 / ((n:ℝ)+1) * ‖v g - v 1‖^2
  change 2 - 2 * Real.exp (-z) < 1 at hd
  have he : Real.exp z < 2 := by
    have hm := mul_lt_mul_of_pos_right hd (Real.exp_pos z)
    rw [sub_mul,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero] at hm
    linarith
  have h1 : z ≤ 1 := by linarith [Real.add_one_le_exp z]
  unfold z at h1
  rwa [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1),mul_one] at h1

end LinearTest.Kazhdan.Cover

end
