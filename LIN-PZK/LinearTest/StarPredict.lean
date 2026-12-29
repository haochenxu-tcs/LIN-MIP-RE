import LinearTest.StarDiagonal

/-! # Correcting small seventh differences by extrapolation

Predict the value at x using only x+h through x+7h. Independent predictions
commute. Their mean disagreement is small even at a prescribed base point.
-/
noncomputable section
namespace LinearTest.Star
open Finset
open scoped BigOperators Classical

variable {Ω : Type} [AddCommGroup Ω] {p : ℕ}

def predict (h : Ω) (f : Ω → ZMod p) := diff (step h) 7 f + f

omit [AddCommGroup Ω] in
theorem diff_sub (A : Ω → Ω) (n : ℕ) (f g : Ω → ZMod p) :
    diff A n (f-g) = diff A n f - diff A n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [diff_succ,ih,delta_sub,diff_succ,diff_succ]

omit [AddCommGroup Ω] in
theorem diff_add (A : Ω → Ω) (n : ℕ) (f g : Ω → ZMod p) :
    diff A n (f+g) = diff A n f + diff A n g := by
  have h := diff_sub A n (f+g) g
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem predict_sub (h : Ω) (f g : Ω → ZMod p) :
    predict h (f-g) = predict h f - predict h g := by
  rw [predict,predict,predict,diff_sub]
  abel

theorem predict_error (h : Ω) (f : Ω → ZMod p) : predict h f - f = diff (step h) 7 f :=
  add_sub_cancel_right _ _

theorem predict_comm (h k : Ω) (f : Ω → ZMod p) :
    predict h (predict k f) = predict k (predict h f) := by
  unfold predict
  rw [diff_add,diff_add,diff_comm (A := step h) (B := step k)
    (by intro x; unfold step; abel) 7 7 f]
  abel

theorem diff_vanish (h : Ω) (n : ℕ) (f : Ω → ZMod p) (x : Ω)
    (hf : ∀ i : ℕ, i < n → f (x + (i+1) • h) = 0) :
    diff (step h) n f x = (-1)^n * f x := by
  induction n generalizing x with
  | zero => simp [diff]
  | succ n ih =>
    rw [diff_succ,delta,step,ih (x+h) (fun i hi => by
      rw [show x+h+(i+1) • h = x+(i+1+1) • h by rw [add_nsmul h (i+1) 1,one_nsmul];abel]
      exact hf _ (by omega)),ih x (fun i hi => hf i (by omega))]
    have hz : f (x+h) = 0 := by simpa using hf 0 (by omega)
    rw [hz,pow_succ]
    ring

theorem predict_bound (h : Ω) (f : Ω → ZMod p) (x : Ω) :
    nz (predict h f x) ≤ ∑ i ∈ range 7, nz (f (x + (i+1) • h)) := by
  by_cases hf : ∀ i : ℕ, i < 7 → f (x + (i+1) • h) = 0
  · have hz : predict h f x = 0 := by
      rw [predict,Pi.add_apply,diff_vanish h 7 f x hf]
      ring
    rw [hz,show nz (0 : ZMod p) = 0 by simp [nz]]
    exact sum_nonneg fun _ _ => nz_nn _
  push_neg at hf
  obtain ⟨i,hi,hf⟩ := hf
  apply le_trans _ (single_le_sum (s := range 7)
    (fun j _ => nz_nn (f (x + (j+1) • h))) (mem_range.mpr hi))
  simp only [nz,if_neg hf]
  split <;> simp

variable [Fintype Ω] [Fact p.Prime] [Module (ZMod p) Ω]

theorem predict_mean (hp : 12 < p) (f : Ω → ZMod p) (x : Ω) :
    (𝔼 h, nz (predict h f x)) ≤ 7 * cost f := by
  apply le_trans (expect_le_expect (s := univ) (fun h _ => predict_bound h f x))
  rw [expect_sum_comm]
  have he (i : ℕ) (hi : i ∈ range 7) :
      (𝔼 h, nz (f (x + (i+1) • h))) = cost f := by
    have ha : ((i+1 : ℕ) : ZMod p) ≠ 0 :=
      small_nonzero (by omega) (by have := mem_range.mp hi; omega)
    refine Fintype.expect_equiv ((Equiv.smulRight (β := Ω) ha).trans (Equiv.addLeft x))
      _ _ (fun h => ?_)
    change nz (f (x + (i+1) • h)) = nz (f (x + ((i+1 : ℕ) : ZMod p) • h))
    rw [Nat.cast_smul_eq_nsmul]
  rw [sum_congr rfl he]
  simp

theorem predict_compare (hp : 12 < p) (f g : Ω → ZMod p) (x : Ω) :
    (𝔼 h, nz (predict h f x - predict h g x)) ≤ 7 * cost (f-g) := by
  simpa only [predict_sub,Pi.sub_apply] using predict_mean hp (f-g) x

theorem predict_pair (hp : 12 < p) (f : Ω → ZMod p) {ε : ℝ}
    (hε : ∀ h, cost (diff (step h) 7 f) ≤ ε) (x : Ω) :
    (𝔼 h, 𝔼 k, nz (predict h f x - predict k f x)) ≤ 14 * ε := by
  have h1 (k : Ω) : (𝔼 h, nz (predict h f x - predict h (predict k f) x)) ≤ 7*ε := by
    simp_rw [nz_symm (predict _ f x)]
    apply (predict_compare hp (predict k f) f x).trans
    rw [predict_error]
    exact mul_le_mul_of_nonneg_left (hε k) (by norm_num)
  apply le_trans (expect_le_expect (s := univ) (fun h _ => expect_le_expect (s := univ)
    (fun k _ => nz_tri (predict h f x) (predict k f x) (predict h (predict k f) x))))
  simp only [expect_add_distrib]
  rw [show (14 : ℝ) = 7+7 by norm_num,add_mul]
  apply add_le_add
  · rw [expect_comm]
    exact expect_le univ_nonempty fun k _ => h1 k
  · refine expect_le univ_nonempty fun h _ => ?_
    simpa only [predict_comm h,nz_symm (predict _ f x)] using h1 h

end LinearTest.Star
