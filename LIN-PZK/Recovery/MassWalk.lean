import LinearTest.StarCounts
import Mathlib.Tactic.Abel

/-!
# Weighted neighbor walk for original flags

All quadratic forms count flags before pruning. In particular parallel
panels contribute with their original incidence multiplicities.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical

variable {F V E : Type} [Fintype F] (G : Corners F V E)

def walk (f : V → ℝ) (x : V) : ℝ := G.avg x (fun i => f (G.head i))
def dot (f g : V → ℝ) : ℝ := G.mean (fun x => f x * g x)
def diss (f : V → ℝ) : ℝ := G.second f - G.pair f f
def shift (l : ℝ) (f : V → ℝ) : V → ℝ := G.walk f - l • f
def quad (l : ℝ) (f : V → ℝ) := G.dot (G.walk f - f) (G.shift l f)

/-- On an empty flag space all averages vanish, so none of the bounds
on a single graph require a nonemptiness assumption. -/
theorem flag_const_le {a : ℝ} (ha : 0 ≤ a) : (𝔼 _i : F, a) ≤ a := by
  cases isEmpty_or_nonempty F with
  | inl h => simpa using ha
  | inr h => simp

theorem dot_self (f : V → ℝ) : G.dot f f = G.second f := by
  simp only [dot,second,sq]

theorem dot_sym (f g : V → ℝ) : G.dot f g = G.dot g f := by
  unfold dot; simp only [mul_comm]

theorem dot_add (f g h : V → ℝ) : G.dot (f+g) h = G.dot f h + G.dot g h := by
  simp only [dot,mean,Pi.add_apply,add_mul,expect_add_distrib]

theorem dot_minus (f g h : V → ℝ) : G.dot (f-g) h = G.dot f h - G.dot g h := by
  simp only [dot,mean,Pi.sub_apply,sub_mul,expect_sub_distrib]

theorem dot_scale (a : ℝ) (f g : V → ℝ) : G.dot (a • f) g = a * G.dot f g := by
  simp only [dot,mean,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_expect]

theorem dot_add_r (f g h : V → ℝ) : G.dot f (g+h) = G.dot f g + G.dot f h := by
  rw [G.dot_sym,G.dot_add,G.dot_sym g,G.dot_sym h]

theorem dot_minus_r (f g h : V → ℝ) : G.dot f (g-h) = G.dot f g - G.dot f h := by
  rw [G.dot_sym,G.dot_minus,G.dot_sym g,G.dot_sym h]

theorem dot_scale_r (a : ℝ) (f g : V → ℝ) : G.dot f (a • g) = a * G.dot f g := by
  rw [G.dot_sym,G.dot_scale,G.dot_sym]

theorem walk_box {a : ℝ} {f : V → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 a) (x : V) :
    G.walk f x ∈ Set.Icc 0 a :=
  ⟨expect_nonneg (fun _ _ => (hf _).1),
    expect_le (G.star_pos x) (fun _ _ => (hf _).2)⟩

theorem walk_add (f g : V → ℝ) : G.walk (f+g) = G.walk f + G.walk g := by
  ext x
  simp only [walk,avg,Pi.add_apply,expect_add_distrib]

theorem walk_minus (f g : V → ℝ) : G.walk (f-g) = G.walk f - G.walk g := by
  ext x
  simp only [walk,avg,Pi.sub_apply,expect_sub_distrib]

theorem walk_scale (a : ℝ) (f : V → ℝ) : G.walk (a • f) = a • G.walk f := by
  ext x
  simp only [walk,avg,Pi.smul_apply,smul_eq_mul,← mul_expect]

theorem head_mean (f : V → ℝ) : (𝔼 i, f (G.head i)) = G.mean f :=
  G.swap_avg (f ∘ G.base)

theorem diss_edge (f : V → ℝ) :
    (𝔼 i, (f (G.base i) - f (G.head i))^2) = 2 * G.diss f := by
  have hh := G.head_mean (fun x => f x ^ 2)
  change (𝔼 i, f (G.head i)^2) = G.second f at hh
  simp only [sub_sq,mul_assoc,expect_add_distrib,expect_sub_distrib,← mul_expect,hh]
  unfold diss pair second mean
  ring

theorem diss_nonneg (f : V → ℝ) : 0 ≤ G.diss f := by
  have h : 0 ≤ 𝔼 i, (f (G.base i)-f (G.head i))^2 := expect_nonneg fun _ _ => sq_nonneg _
  rw [G.diss_edge] at h
  linarith

variable [Fintype V]

theorem walk_mean (f : V → ℝ) : G.mean (G.walk f) = G.mean f :=
  (condition G.base (f ∘ G.head)).trans (G.head_mean f)

theorem dot_walk (f g : V → ℝ) : G.dot f (G.walk g) = G.pair f g :=
  weight G.base f (g ∘ G.head)

theorem walk_sym (f g : V → ℝ) : G.dot (G.walk f) g = G.dot f (G.walk g) := by
  rw [G.dot_sym,G.dot_walk,G.dot_walk,G.pair_symm]

theorem walk_second (f : V → ℝ) : G.second (G.walk f) ≤ G.second f := by
  have h : 0 ≤ 𝔼 i, (G.walk f (G.base i) - f (G.head i))^2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  have h₀ := G.head_mean (fun x => f x ^ 2)
  have h₁ := (G.dot_walk (G.walk f) f).symm.trans (G.dot_self (G.walk f))
  simp only [sub_sq,mul_assoc,expect_add_distrib,expect_sub_distrib,← mul_expect] at h
  unfold pair second mean at *
  linarith only [h,h₀,h₁]

theorem quad_formula (l : ℝ) (f : V → ℝ) :
    G.quad l f = G.second (G.walk f) - (1+l) * G.pair f f + l * G.second f := by
  unfold quad shift
  simp only [G.dot_minus,G.dot_minus_r,G.dot_scale_r,G.dot_self]
  rw [G.dot_sym (G.walk f) f,G.dot_walk]
  ring

theorem quad_le {l : ℝ} (hl : l ≤ 1) (f : V → ℝ) :
    G.quad l f ≤ 2 * G.diss f := by
  rw [G.quad_formula]
  have h := mul_le_of_le_one_left (G.diss_nonneg f) hl
  unfold diss at *
  linarith only [h,G.walk_second f]

theorem shift_sym (l : ℝ) (f g : V → ℝ) :
    G.dot (G.shift l f) g = G.dot f (G.shift l g) := by
  simp only [shift,G.dot_minus,G.dot_minus_r,G.dot_scale,G.dot_scale_r,G.walk_sym f g]

omit [Fintype V] in
theorem shift_minus (l : ℝ) (f : V → ℝ) :
    G.shift l (G.walk f-f) = G.walk (G.shift l f) - G.shift l f := by
  simp only [shift,G.walk_minus,G.walk_scale,smul_sub]
  abel

omit [Fintype V] in
theorem shift_add (l a : ℝ) (f g : V → ℝ) :
    G.shift l (f+a • g) = G.shift l f + a • G.shift l g := by
  simp only [shift,G.walk_add,G.walk_scale,smul_add,smul_sub,smul_smul,mul_comm l a]
  abel

theorem quad_expand (l a : ℝ) (f g : V → ℝ) :
    G.quad l (f+a • g) = G.quad l f +
      2*a * G.dot (G.walk g - g) (G.shift l f) + a^2 * G.quad l g := by
  have hs : G.dot (G.walk f - f) (G.shift l g) = G.dot (G.walk g - g) (G.shift l f) := by
    rw [← G.shift_sym, G.shift_minus]
    simp only [G.dot_minus,G.walk_sym]
    rw [G.dot_sym (G.shift l f) (G.walk g),G.dot_sym (G.shift l f) g]
    rw [G.walk_sym]
  unfold quad
  rw [G.shift_add,G.walk_add,G.walk_scale,
    show G.walk f + a • G.walk g - (f+a • g) = G.walk f - f + a • (G.walk g - g) by
      rw [smul_sub]; abel,G.dot_add,G.dot_add_r,G.dot_scale_r,G.dot_scale,G.dot_add_r,
    G.dot_scale_r,hs]
  ring

theorem quad_descent {l : ℝ} (hl : l ≤ 1) (f : V → ℝ) :
    G.quad l (f+(1/2:ℝ) • G.shift l f) ≤ G.quad l f - G.diss (G.shift l f)/2 := by
  have hid (g : V → ℝ) : G.dot (G.walk g-g) g = - G.diss g := by
    rw [G.dot_minus,G.walk_sym,G.dot_walk,G.dot_self,diss];ring
  rw [G.quad_expand,hid]
  linarith only [G.quad_le hl (G.shift l f)]

end LinearTest.Pruning.Corners
