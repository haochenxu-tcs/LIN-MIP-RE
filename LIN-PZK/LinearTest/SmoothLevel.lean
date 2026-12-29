import LinearTest.SmoothWalk
/-! # Rounding almost-invariant vectors by disjoint bands. -/
noncomputable section
namespace LinearTest.Smooth
open ExpanderMass Decomp Equiv Finset
open scoped Classical symmDiff
variable {I X : Type} [Fintype I] [Fintype X]

def level (f : Vec X) (t : ℝ) := {x | t < ‖f x‖}
def band (f : Vec X) (t w : ℝ) := {x | t < ‖f x‖ ∧ ‖f x‖ ≤ t+w}

theorem level_dist (f : Vec X) (s : Set X) {t : ℝ} (hl : 1/4 ≤ t) (hu : t ≤ 3/4) :
    mass (level f t ∆ s) ≤ 16 * ‖f - mark s‖^2 := by
  rw [mass_eq,vec_sq,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [PiLp.sub_apply,mark_ap]
  split_ifs with hx hs
  · simp [Set.mem_symmDiff,level,hs] at hx
    have h := norm_sub_norm_le (1 : ℂ) (f x)
    rw [norm_one,norm_sub_rev] at h
    nlinarith
  · simp [Set.mem_symmDiff,level,hs] at hx
    rw [sub_zero]
    nlinarith
  · positivity
  · positivity

theorem edge_level (f : Vec X) (p : Perm X) (t : ℝ) {w : ℝ} (hw : 0 < w) :
    mass (boundary p (level f t)) ≤ mass (band f t w) + ‖move p f - f‖^2 / w^2 := by
  rw [mass_eq,mass_eq,grad_eq,sum_div,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split_ifs with hx hb
  · exact le_add_of_nonneg_right (by positivity)
  · simp [boundary,level] at hx
    simp [band,hx.1] at hb
    rw [zero_add,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ hw.le
      (le_trans (by linarith [hx.2]) (norm_sub_norm_le (f x) (f (p x)))) _
  · positivity
  · positivity

def tick (w : ℝ) {m : ℕ} (j : Fin m) := 1/4 + (j.val : ℝ)*w

theorem light_band (f : Vec X) (m : ℕ) (hm : 0 < (m : ℝ)) (w : ℝ) (hw : 0 < w)
    (hmw : m * w = 1/2) :
    ∃ t : ℝ, 1/4 ≤ t ∧ t ≤ 3/4 ∧ m * mass (band f t w) ≤ 16 * ‖f‖^2 := by
  have hdis (j k : Fin m) (hjk : j < k) (x : X) (hj : x ∈ band f (tick w j) w)
      (hk : x ∈ band f (tick w k) w) : False := by
    have h : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val from hjk)
    have h' := mul_le_mul_of_nonneg_right h hw.le
    unfold tick at hj hk
    linarith [hj.2,hk.1]
  have ht (j : Fin m) : 1/4 ≤ tick w j := le_add_of_nonneg_right (by positivity)
  have hsum : ∑ j : Fin m, mass (band f (tick w j) w) ≤ 16 * ‖f‖^2 := by
    simp only [mass_eq,vec_sq,mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    by_cases hh : ∃ j : Fin m, x ∈ band f (tick w j) w
    · obtain ⟨j,hj⟩ := hh
      rw [sum_eq_single j,if_pos hj]
      · nlinarith [ht j, hj.1]
      · intro k _ hk
        refine if_neg fun h => ?_
        rcases lt_or_gt_of_ne hk with hlt|hlt
        · exact hdis k j hlt x h hj
        exact hdis j k hlt x hj h
      · simp
    · push_neg at hh
      simp only [if_neg (hh _),sum_const_zero]
      positivity
  have hmn : 0 < m := by exact_mod_cast hm
  obtain ⟨j,-,hj⟩ := exists_min_image (univ : Finset (Fin m))
    (fun k => mass (band f (tick w k) w)) ⟨⟨0,hmn⟩,mem_univ _⟩
  refine ⟨tick w j,ht j,?_,?_⟩
  · have h : (j.val : ℝ) < m := by exact_mod_cast j.isLt
    unfold tick
    linarith [mul_lt_mul_of_pos_right h hw]
  · have hb := sum_le_sum (s := univ) hj
    simpa using hb.trans hsum

end LinearTest.Smooth
