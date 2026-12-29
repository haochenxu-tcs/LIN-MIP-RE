import LinearTest.AtomMatch
import LinearTest.AtomSign

/-!
# Quantitative comparison of the tensor overlap and heavy-pair matching

P G.2, E 9.2. The unnormalized overlap is at most the total dimension.
The deficit is comparable to the omitted mass in the same strict-majority
matching used to number points. Zero-rank entries contribute zero.
-/
noncomputable section
namespace LinearTest.Atom
open Finset Matching
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A]

def overlap (r : A → ℕ) (m : A → A → ℝ) : ℝ :=
  ∑ b, ∑ a, m b a ^ 2 / Real.sqrt ((r b : ℝ) * r a)

variable {r : A → ℕ} {m : A → A → ℝ} {ε δ : ℝ}

omit [DecidableEq A] in
theorem deficit_sum (h : Coupling r m) :
    (Fintype.card (Pt r) : ℝ) - overlap r m =
      ∑ b, ∑ a, (m b a - m b a ^ 2 / Real.sqrt ((r b : ℝ) * r a)) := by
  simp only [overlap,Pt,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,
    sum_sub_distrib,h.row]

private theorem entry_lower {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : x ≤ z) :
    (if y < 2*x ∧ z < 2*x then 0 else x) ≤ 4 * (x - x^2 / Real.sqrt (y*z)) := by
  rcases hx.eq_or_lt with rfl|hx'
  · simp
  have hq := mul_le_mul hy hz hx (hx.trans hy)
  have hr : x ≤ Real.sqrt (y*z) := Real.le_sqrt_of_sq_le (by rw [sq]; exact hq)
  have hp := hx'.trans_le hr
  split
  · have he : x^2 / Real.sqrt (y*z) ≤ x :=
      (div_le_iff₀ hp).mpr (by rw [sq]; exact mul_le_mul_of_nonneg_left hr hx)
    linarith only [he]
  · rename_i hf
    have hk : 2*x*x ≤ y*z := by
      by_cases h : y < 2*x
      · have hg := le_of_not_gt (fun h' => hf ⟨h,h'⟩)
        rw [mul_comm (2*x)]
        exact mul_le_mul hy hg (by positivity) (hx.trans hy)
      · exact mul_le_mul (le_of_not_gt h) hz hx (hx.trans hy)
    have hs : 4*x/3 ≤ Real.sqrt (y*z) := Real.le_sqrt_of_sq_le (by
      linarith only [hk,sq_nonneg x])
    have he : x^2 / Real.sqrt (y*z) ≤ 3*x/4 :=
      (div_le_iff₀ hp).mpr (by linarith only [mul_le_mul_of_nonneg_left hs hx])
    linarith only [he]

omit [DecidableEq A] in
theorem lost_of_overlap (h : Coupling r m) :
    lost r m ≤ 4 * ((Fintype.card (Pt r) : ℝ) - overlap r m) := by
  rw [deficit_sum h,lost,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hle := mass_le h b a
  rw [Nat.cast_min,le_min_iff] at hle
  have hu := entry_lower (h.nn b a) hle.2 hle.1
  by_cases he : Hit r m b a <;> unfold Hit at he <;> simpa only [Hit,he,if_true,if_false] using hu

private theorem entry_upper {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : x ≤ z) :
    2 * (x - x^2 / Real.sqrt (y*z)) ≤
        2 * (if y < 2*x ∧ z < 2*x then 0 else x) +
        ((if y < 2*x ∧ z < 2*x then y-x else 0) +
         (if y < 2*x ∧ z < 2*x then z-x else 0)) := by
  split
  · rcases hx.eq_or_lt with rfl|hx'
    · simp; linarith
    have hq := mul_le_mul hy hz hx (hx.trans hy)
    have hr : x ≤ Real.sqrt (y*z) := Real.le_sqrt_of_sq_le (by rw [sq]; exact hq)
    have hs : Real.sqrt (y*z) ≤ (y+z)/2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by linarith only [sq_nonneg (y-z)]⟩
    have ht : 2*x - Real.sqrt (y*z) ≤ x^2 / Real.sqrt (y*z) :=
      (le_div_iff₀ (hx'.trans_le hr)).mpr (by
        linarith only [sq_nonneg (x-Real.sqrt (y*z))])
    linarith only [hs,ht]
  · linarith only [show 0 ≤ x^2 / Real.sqrt (y*z) by positivity]

private theorem row_slack (h : Coupling r m) :
    (∑ b, ∑ a, if Hit r m b a then (r b : ℝ)-m b a else 0) ≤ lost r m := by
  refine sum_le_sum fun b _ => ?_
  by_cases he : ∃ a, Hit r m b a
  · obtain ⟨i,hi⟩ := he
    have hiff (a) : Hit r m b a ↔ a = i :=
      ⟨fun h' => row_unique h h' hi,fun e => e.symm ▸ hi⟩
    simp_rw [hiff]
    rw [sum_ite_eq',if_pos (mem_univ i)]
    have hr (a) : (if a = i then (0:ℝ) else m b a) = m b a - if a = i then m b a else 0 := by
      split <;> simp
    simp_rw [hr]
    rw [sum_sub_distrib,h.row,sum_ite_eq',if_pos (mem_univ i)]
  · push_neg at he
    simp only [he,if_false,sum_const_zero]
    exact sum_nonneg fun i _ => h.nn _ _

private theorem col_slack (h : Coupling r m) :
    (∑ b, ∑ a, if Hit r m b a then (r a : ℝ)-m b a else 0) ≤ lost r m := by
  have h' := row_slack (Matching.reverse h)
  rw [lost_flip,sum_comm] at h'
  refine le_trans (le_of_eq ?_) h'
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  by_cases hx : Hit r m b a
  · rw [if_pos hx, if_pos (show Hit r (flip m) a b from ⟨hx.2,hx.1⟩)]
    rfl
  · rw [if_neg hx, if_neg (show ¬Hit r (flip m) a b from fun hy => hx ⟨hy.2,hy.1⟩)]

theorem deficit_lost (h : Coupling r m) :
    (Fintype.card (Pt r) : ℝ) - overlap r m ≤ 2 * lost r m := by
  rw [deficit_sum h]
  have hh := add_le_add (le_refl (2 * lost r m)) (add_le_add (row_slack h) (col_slack h))
  suffices 2 * (∑ b, ∑ a, (m b a - m b a ^ 2 / Real.sqrt ((r b : ℝ) * r a))) ≤
      2 * lost r m + (lost r m + lost r m) by linarith only [this]
  apply le_trans _ hh
  simp only [lost,Hit,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun a _ => ?_
  have hle := mass_le h b a
  rw [Nat.cast_min,le_min_iff] at hle
  have hu := entry_upper (h.nn b a) hle.2 hle.1
  by_cases he : Hit r m b a <;> unfold Hit at he <;> simpa only [he,if_true,if_false] using hu

theorem deficit_le (h : Coupling r m)
    (hf : ∀ s : A → Bool, ∃ g, Cost m (signs s) g ≤ ε)
    (hb : ∀ s : A → Bool, ∃ g, Cost (flip m) (signs s) g ≤ δ) :
    (Fintype.card (Pt r) : ℝ) - overlap r m ≤ 8 * (ε + δ) := by
  linarith only [deficit_lost h,lost_le h hf hb]

theorem sign_transfer (h : Coupling r m) (s : A → Bool) :
    ∃ t : A → Bool, Cost m (signs s) (signs t) ≤ 4 * lost r m := by
  let t (b : A) : Bool := if he : ∃ a, Hit r m b a then s he.choose else false
  refine ⟨t, ?_⟩
  rw [Cost,lost,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : Hit r m b a
  · have he : ∃ i, Hit r m b i := ⟨a,ha⟩
    have ht : t b = s a := by
      rw [show t b = s he.choose by simp [t,he],row_unique h he.choose_spec ha]
    simp [ha,signs,ht]
  · rw [if_neg ha,mul_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (h.nn b a)
    have hn : ‖(-1 : ℂ) - 1‖ = 2 := by rw [norm_sub_rev]; norm_num
    cases hs : s a <;> cases ht : t b <;> norm_num [signs,hs,ht,hn]

end LinearTest.Atom
