import LinearTest.InternalCuts
import LinearTest.CheegerDouble

/-! # Quantitative mixing of the lazy conjugation walk

The estimate is on the whole normalized trace Hilbert space, including
non-bounded vectors. No spectral theorem for infinite-dimensional spaces
is needed.
-/
noncomputable section
namespace LinearTest.Internal
open Filter Finset
open scoped BigOperators Topology InnerProductSpace

variable {J : Type} [Fintype J] [Nonempty J]

section Mean
variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

def mean (x : J → E) : E := (Fintype.card J : ℝ)⁻¹ • ∑ j, x j

theorem sq_mean_le (x : J → E) : ‖mean x‖ ^ 2 ≤ 𝔼 j, ‖x j‖ ^ 2 := by
  have he : ‖mean x‖ ≤ 𝔼 j, ‖x j‖ := by
    rw [mean,norm_smul,Real.norm_of_nonneg (by positivity),expect_eq_sum_div_card,
      card_univ,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  simpa only [one_pow,one_mul,Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ : J => (1 : ℝ)) (fun j => ‖x j‖)

theorem mean_sub (x : J → E) (y : E) :
    mean x - y = mean (fun j => x j - y) := by
  rw [mean,mean,sum_sub_distrib,sum_const,card_univ,smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

def halfSum (x y : E) : E := (1/2 : ℝ) • (x+y)

theorem halfSum_self (x : E) : halfSum x x = x := by
  rw [halfSum, ← two_smul ℝ,smul_smul]
  norm_num

theorem halfSum_sub (x y z : E) :
    halfSum x y - z = halfSum (x-z) (y-z) := by
  conv_lhs => rhs; rw [← halfSum_self z]
  rw [halfSum,halfSum,halfSum,← smul_sub]
  congr 1
  abel

end Mean

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : G →* (E ≃ₗᵢ[ℂ] E))

theorem halfSum_sq (v w : E) : ‖halfSum v w‖^2 =
    (‖v‖^2 + ‖w‖^2)/2 - ‖v-w‖^2 / 4 := by
  rw [halfSum,norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  nlinarith only [parallelogram_law_with_norm ℂ v w]

def pairStep (g : G) (x : E) :=
  halfSum (halfSum x (π g x)) (halfSum x (π g⁻¹ x))

def lazyWalk (s : J → G) (x : E) := mean fun j => pairStep π (s j) x

theorem pairStep_est (g : G) (x y : E) (hy : y ∈ RelativeT.fixed π ⊤) :
    ‖pairStep π g x - y‖^2 ≤ ‖x-y‖^2 - ‖π g x - x‖^2/4 := by
  have he (a : G) : ‖π a x - y‖ = ‖x-y‖ := by
    conv_lhs => rhs; rhs; rw [← hy a (Subgroup.mem_top _)]
    rw [← map_sub,LinearIsometryEquiv.norm_map]
  have hi : ‖x - π g⁻¹ x‖ = ‖π g x - x‖ := by
    rw [← (π g).norm_map (x - π g⁻¹ x),map_sub,← RelativeT.act_mul,mul_inv_cancel,map_one]
    rfl
  rw [pairStep,halfSum_sub,halfSum_sq]
  refine (sub_le_self _ (by positivity)).trans ?_
  rw [halfSum_sub,halfSum_sub,halfSum_sq,halfSum_sq,he,he,
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,hi,norm_sub_rev x (π g x)]
  exact le_of_eq (by ring)

theorem lazyWalk_est (s : J → G) (x y : E) (hy : y ∈ RelativeT.fixed π ⊤) :
    ‖lazyWalk π s x - y‖^2 ≤
      ‖x-y‖^2 - (1 / (4 * Fintype.card J)) * ∑ j, ‖π (s j) x - x‖^2 := by
  rw [lazyWalk,mean_sub]
  refine (sq_mean_le _).trans ((expect_le_expect (fun j _ => pairStep_est π (s j) x y hy)).trans ?_)
  rw [expect_sub_distrib,Fintype.expect_const,← expect_div,expect_eq_sum_div_card,card_univ]
  exact le_of_eq (by ring)

variable [CompleteSpace E]

theorem project_walk (s : J → G) (x : E) :
    project π (lazyWalk π s x) = project π x := by
  unfold lazyWalk mean
  rw [ContinuousLinearMap.map_smul_of_tower,map_sum]
  have he (g : G) : project π (pairStep π g x) = project π x := by
    simp only [pairStep,halfSum,ContinuousLinearMap.map_smul_of_tower,map_add,project_action]
    exact (halfSum_self (halfSum (project π x) (project π x))).trans (halfSum_self _)
  simp only [he,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [inv_mul_cancel₀ (by positivity),one_smul]

theorem walk_mixing [Countable G] (h : RelativeT.Property G ⊤)
    {s : J → G} (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (a : ℕ) (x : E),
      ‖(lazyWalk π s)^[a] x - project π x‖ ≤ q^a * ‖x‖ := by
  obtain ⟨k,hk,hg⟩ := generator_energy π h hs
  let c := k^2 / (4 * Fintype.card J)
  have hc : 0 < c := by unfold c; positivity
  let q := Real.sqrt (max 0 (1-c))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq' : q < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    rw [one_pow]
    exact max_lt zero_lt_one (sub_lt_self _ hc)
  have he (x : E) : ‖lazyWalk π s x - project π x‖ ≤ q * ‖x - project π x‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hq (norm_nonneg _))
    rw [mul_pow, show q^2 = max 0 (1-c) from Real.sq_sqrt (le_max_left _ _)]
    refine (lazyWalk_est π s x _ (project_fixed π x)).trans ?_
    have hle := mul_le_mul_of_nonneg_left (hg x)
      (by positivity : 0 ≤ 1 / (4 * (Fintype.card J : ℝ)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 0 (1-c)) (sq_nonneg _))
    refine (sub_le_sub_left hle _).trans_eq ?_
    unfold c
    ring
  have hp (a : ℕ) (x : E) : project π ((lazyWalk π s)^[a] x) = project π x := by
    induction a with
    | zero => rfl
    | succ a ih => rw [Function.iterate_succ_apply',project_walk,ih]
  refine ⟨q,hq,hq',fun a x => ?_⟩
  induction a with
  | zero =>
    simpa only [Function.iterate_zero_apply,pow_zero,one_mul,zero_sub,norm_neg] using
      project_nearest π x 0 (Submodule.zero_mem _)
  | succ a ih =>
    have hb := he ((lazyWalk π s)^[a] x)
    rw [hp] at hb
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left ih hq)

end LinearTest.Internal
