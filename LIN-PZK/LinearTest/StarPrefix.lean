import LinearTest.StarPrefixMix

/-! # H2 and H3 with explicit finite-size errors

The only global walk estimate needed here is H1 on nonnegative tests
bounded by two. Its additive error may vary with the object. The use of
square roots keeps all the tests bounded even at prefixes with tiny
positive deleted mass. The case of a zero mass is included.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical
variable {F V E : Type} [Fintype F] (G : Corners F V E)
    {p v e q l γ ε : ℝ} {B : Set V} {R : Set E}

def ApproxH1 (q l ε : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ x, f x ∈ Set.Icc (0:ℝ) 2) →
    G.pair f f ≤ q * (G.mean f)^2 + l * G.second f + ε

theorem Bmass_le (B : Set V) : G.Bmass B ≤ 1 := by
  cases isEmpty_or_nonempty F with
  | inl h => simp [Bmass]
  | inr h => exact expect_le univ_nonempty fun _ _ => (ind_mem _).2

theorem Rmass_le (R : Set E) : G.Rmass R ≤ 1 := by
  cases isEmpty_or_nonempty F with
  | inl h => simp [Rmass]
  | inr h => exact expect_le univ_nonempty fun _ _ => (ind_mem _).2

theorem H2 [Fintype V] (hp : 0 < p) (hv : 0 ≤ v) (h : G.Reach p v e B R)
    (hw : G.ApproxH1 q l ε) :
    v * G.Bmass B ≤ q * (G.Bmass B)^2 + l * G.Bmass B + G.Rmass R + ε := by
  have hb := hw (fun x => ind (x ∈ B)) fun _ =>
    ⟨(ind_mem _).1,(ind_mem _).2.trans (by norm_num)⟩
  simp only [second,ind_sq] at hb
  apply (G.vertex_count hp hv h).trans
  change G.pair _ _ ≤ q * (G.Bmass B)^2 + l * G.Bmass B + ε at hb
  linarith only [hb]

theorem scalar_test {a b u t : ℝ}
    (hu : u^2 = a) (ht : t^2 = b) :
    (u*b+t*a)^2 ≤ 2*(a+b)*(a*b) ∧ 2*(u^2*b+t^2*a) = 4*(a*b) := by
  constructor
  · have h := sq_nonneg (u*b-t*a)
    rw [sub_sq,mul_pow,mul_pow,hu,ht] at h
    rw [add_sq,mul_pow,mul_pow,hu,ht]
    linarith only [h]
  rw [hu,ht]
  ring

theorem test_bound {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (f g : V → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (hu' : u ≤ 1) (ht' : t ≤ 1)
    (hl : 0 ≤ l) (hw : G.ApproxH1 q l ε) :
    2*(u*t)*G.pair f g ≤ q*(u*G.mean f + t*G.mean g)^2 +
      l * (2*(u^2*G.second f+t^2*G.second g)) + ε := by
  let h := fun x => u*f x + t*g x
  have hh := hw h fun x => ⟨add_nonneg (mul_nonneg hu (hf x).1) (mul_nonneg ht (hg x).1),
    by change _ + _ ≤ (2:ℝ)
       rw [show (2:ℝ) = 1+1 by norm_num]
       exact add_le_add (mul_le_one₀ hu' (hf x).1 (hf x).2) (mul_le_one₀ ht' (hg x).1 (hg x).2)⟩
  have h₁ : G.mean h = u*G.mean f+t*G.mean g := by
    simp only [mean,h,expect_add_distrib,← mul_expect]
  have h₂ : G.second h ≤ 2*(u^2*G.second f+t^2*G.second g) := by
    unfold second mean
    rw [mul_expect,mul_expect,← expect_add_distrib,mul_expect]
    apply expect_le_expect
    intro i _
    dsimp only [h]
    linarith only [sq_nonneg (u*f (G.base i)-t*g (G.base i))]
  have h₃ : 2*(u*t)*G.pair f g ≤ G.pair h h := by
    rw [two_mul,add_mul]
    conv_lhs => rhs;rw [G.pair_symm]
    unfold pair
    rw [mul_expect,mul_expect,← expect_add_distrib]
    apply expect_le_expect
    intro i _
    dsimp only [h]
    linarith only [mul_nonneg (sq_nonneg u) (mul_nonneg (hf (G.base i)).1 (hf (G.head i)).1),
      mul_nonneg (sq_nonneg t) (mul_nonneg (hg (G.base i)).1 (hg (G.head i)).1)]
  rw [h₁] at hh
  exact h₃.trans (hh.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₂ hl)) le_rfl))

variable [Fintype V]

theorem test_mixed (hq : 0 ≤ q) (hl : 0 ≤ l) (hw : G.ApproxH1 q l ε)
    (B : Set V) (R : Set E) :
    2*Real.sqrt (G.Bmass B * G.Rmass R) * G.pair (G.rate R) (fun x => ind (x ∈ B)) ≤
      (2*q*(G.Bmass B+G.Rmass R) + 4*l)*(G.Bmass B*G.Rmass R) + ε := by
  have hb := G.Bmass_nn B
  have hr := G.Rmass_nn R
  have hu := Real.sq_sqrt hb
  have ht := Real.sq_sqrt hr
  have h := G.test_bound (Real.sqrt_nonneg (G.Bmass B)) (Real.sqrt_nonneg (G.Rmass R))
    (G.rate R) (fun x => ind (x ∈ B)) (G.rate_mem R) (fun _ => ind_mem _)
    (Real.sqrt_le_one.mpr (G.Bmass_le B)) (Real.sqrt_le_one.mpr (G.Rmass_le R))
    hl hw
  have h₁ : G.mean (fun x => ind (x ∈ B)) = G.Bmass B := rfl
  have h₂ : G.second (fun x => ind (x ∈ B)) = G.Bmass B := by simp only [second,ind_sq,h₁]
  rw [← Real.sqrt_mul hb,G.mean_rate,h₁,h₂,hu,ht] at h
  have hs := scalar_test hu ht
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left hs.1 hq,
    mul_le_mul_of_nonneg_left (G.second_rate R) (mul_nonneg hl hb)]

theorem Z_bound (hq : 0 ≤ q) (hl : 0 ≤ l) (hg : 0 ≤ γ) (hε : 0 ≤ ε)
    (hw : G.ApproxH1 q l ε) (hc : G.Cross γ) (B : Set V) (R : Set E) :
    G.Z B R ≤ (2*q*(G.Bmass B+G.Rmass R)+4*l+γ)*Real.sqrt (G.Bmass B*G.Rmass R) +
      Real.sqrt ε := by
  have hb := G.Bmass_nn B
  have hr := G.Rmass_nn R
  by_cases hs : Real.sqrt (G.Bmass B*G.Rmass R) ≤ Real.sqrt ε
  · exact (G.Z_le B R).trans (hs.trans (le_add_of_nonneg_left (by positivity)))
  have hs' := lt_of_not_ge hs
  apply le_of_mul_le_mul_left _ ((Real.sqrt_nonneg ε).trans_lt hs')
  rw [mul_add,mul_left_comm,← pow_two,Real.sq_sqrt (mul_nonneg hb hr)]
  have h' := mul_le_mul_of_nonneg_right hs'.le (Real.sqrt_nonneg ε)
  rw [← pow_two,Real.sq_sqrt hε] at h'
  linarith only [G.Z_mix hc B R,G.test_mixed hq hl hw B R,h']

theorem H3 [Fintype E] (hp : 0 < p) (hv : 0 ≤ v) (h : G.Reach p v e B R)
    (hq : 0 ≤ q) (hl : 0 ≤ l) (hg : 0 ≤ γ) (hε : 0 ≤ ε)
    (hw : G.ApproxH1 q l ε) (hc : G.Cross γ) :
    e * G.Rmass R ≤ (2*q*(G.Bmass B+G.Rmass R)+4*l+γ)*Real.sqrt (G.Bmass B*G.Rmass R) +
      (4*v + 4/p + 2*γ)*G.Rmass R + (G.error + Real.sqrt ε) := by
  have hw' := G.W_bound hc hp hv h
  rw [show 4/p = 4*(1/p) by ring]
  linarith only [G.edge_count hp hv h,hw',G.Z_bound hq hl hg hε hw hc B R]

end LinearTest.Pruning.Corners
