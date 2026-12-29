import Recovery.TGram
import Recovery.TData

/-! # Linear interpretation of the integer arithmetic

Slot zero represents the identity and always has zero weight. Every
other slot represents a nonnegative squared displacement. -/
noncomputable section
namespace LinearTest.Kazhdan
open Finset

theorem dot_eq (n : ℕ) (x y : List ℤ) :
    dot n x y = ∑ i : Fin n, x.getD i.val 0 * y.getD i.val 0 := by
  induction n generalizing x y with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih,Fin.sum_univ_succ]
    cases x <;> cases y <;> simp [List.getD_cons_succ]

def eval (d : ℕ → ℝ) : List ℤ → ℝ
  | [] => 0
  | z::v => z * d 0 + eval (fun i => d (i+1)) v
termination_by v => v.length

theorem eval_split (d : ℕ → ℝ) (v : List ℤ) :
    eval d v = (v.headD 0:ℝ) * d 0 + eval (fun i => d (i+1)) v.tail := by
  cases v <;> simp [eval]

theorem eval_bump (d : ℕ → ℝ) (v : List ℤ) (i : ℕ) (z : ℤ) :
    eval d (bump z i v) = z * d i + eval d v := by
  induction i generalizing d v with
  | zero =>
    rw [bump,eval,eval_split d v,Int.cast_add]
    ring
  | succ k ih =>
    rw [bump,eval,ih,eval_split d v]
    ring

theorem eval_go (d : ℕ → ℝ) (f : ℕ → List ℤ → List ℤ) (h : ℕ → ℝ)
    (hf : ∀ i v, eval d (f i v) = h i + eval d v) (n : ℕ) (v : List ℤ) :
    eval d (go f n v) = (∑ i : Fin n, h i.val) + eval d v := by
  induction n generalizing v with
  | zero => simp [go]
  | succ k ih =>
    rw [go,ih,hf,Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last,add_assoc]

theorem eval_form (d : ℕ → ℝ) (w : ℕ → ℕ) (b : ℕ → ℕ → ℕ) (q : ℕ → ℕ → ℤ)
    (n : ℕ) (v : List ℤ) :
    eval d (form n w b q v) = (∑ i : Fin n, ∑ j : Fin n, (q i.val j.val : ℝ) *
      (d (w i.val) + d (w j.val) - d (b i.val j.val))) + eval d v := by
  unfold form
  refine eval_go d _ (fun i => ∑ j : Fin n, (q i j.val : ℝ) *
      (d (w i) + d (w j.val) - d (b i j.val))) ?_ _ _
  intro i _
  refine eval_go d _ (fun j => (q i j : ℝ) * (d (w i) + d (w j) - d (b i j))) ?_ _ _
  intro j v
  rw [eval_bump,eval_bump,eval_bump,Int.cast_neg]
  ring

theorem eval_nonneg (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (v : List ℤ)
    (hv : (v.all fun z => decide (0 ≤ z)) = true) : 0 ≤ eval d v := by
  induction v generalizing d with
  | nil => rw [eval]
  | cons z v ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [eval]
    exact add_nonneg (mul_nonneg (Int.cast_nonneg.mpr hv.1) (hd _))
      (ih (fun i => d (i+1)) (fun i => hd _) hv.2)

theorem remainder_nonneg (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (h0 : d 0 = 0) :
    0 ≤ eval d remainder := by
  rw [eval_split,h0,mul_zero,zero_add]
  exact eval_nonneg _ (fun _ => hd _) _ verified

variable {Γ : Type} [Group Γ]

def labelsOK {n : ℕ} (d : Γ → ℝ) (R : ℕ → ℝ) (a : Fin n → Γ)
    (w : ℕ → ℕ) (b : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, d (a i) = R (w i.val)) ∧
  (∀ i j, d ((a i)⁻¹ * a j) = R (b i.val j.val))

theorem labelsOK.eval_form {n : ℕ} {d : Γ → ℝ} {R : ℕ → ℝ} {a : Fin n → Γ}
    {w : ℕ → ℕ} {b : ℕ → ℕ → ℕ} (h : labelsOK d R a w b)
    (q : ℕ → ℕ → ℤ) (v : List ℤ) :
    eval R (form n w b q v) =
    (∑ i, ∑ j, (q i.val j.val : ℝ) * kernel d (a i) (a j)) + eval R v := by
  rw [Kazhdan.eval_form]
  simp only [kernel,h.1,h.2]

theorem certificate (d : Γ → ℝ) (hp : PSD d)
    (R : ℕ → ℝ) (hd : ∀ i, 0 ≤ R i) (h0 : R 0 = 0)
    (s : Fin 12 → Γ) (w : Fin 23 → Γ)
    (hs : labelsOK d R s refLabels refB)
    (hw : labelsOK d R w auxLabels auxB) :
    R 1 ≤ 10000000000000000 * (∑ i, ∑ j, kernel d (s i) (s j)) := by
  have h := remainder_nonneg R hd h0
  unfold remainder at h
  rw [hs.eval_form,hw.eval_form,eval_bump,eval] at h
  have ha : 0 ≤ ∑ i, ∑ j, (coeff i.val j.val : ℝ) * kernel d (w i) (w j) := by
    simp only [coeff,dot_eq]
    exact Gram.nonneg d hp w (fun i k : Fin 23 => (rows i.val).getD k.val 0)
  simp only [Int.cast_neg,Int.cast_one,Int.cast_ofNat,neg_mul,sum_neg_distrib,
    ← mul_sum,one_mul,add_zero] at h
  linarith only [ha,h]

end LinearTest.Kazhdan
