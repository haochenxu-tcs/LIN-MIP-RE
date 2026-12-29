import LinearTest.StarCore
import Mathlib.Tactic.Ring

/-! # Iterated finite differences in Hamming distance -/
noncomputable section
namespace LinearTest.Star
open Finset
open scoped BigOperators Classical

variable {p : ℕ} {Ω : Type}
theorem nz_nn (a : ZMod p) : 0 ≤ nz a := by unfold nz; split <;> simp

theorem nz_sub (a b : ZMod p) : nz (a-b) ≤ nz a + nz b := by
  unfold nz
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha,hb]
  split <;> norm_num

theorem nz_tri (a b c : ZMod p) : nz (a-b) ≤ nz (a-c) + nz (c-b) := by
  have h := nz_sub (a-c) (b-c)
  rw [sub_sub_sub_cancel_right] at h
  rwa [show nz (c-b) = nz (b-c) by simp [nz,sub_eq_zero,eq_comm]]

theorem nz_symm (a b : ZMod p) : nz (a-b) = nz (b-a) := by
  simp [nz,sub_eq_zero,eq_comm]

def delta (A : Ω → Ω) (f : Ω → ZMod p) (x : Ω) := f (A x) - f x

def diff (A : Ω → Ω) (n : ℕ) (f : Ω → ZMod p) := (delta A)^[n] f

theorem delta_sub (A : Ω → Ω) (f g : Ω → ZMod p) :
    delta A (f-g) = delta A f - delta A g := by
  ext x
  simp [delta]
  ring

theorem diff_succ (A : Ω → Ω) (n : ℕ) (f : Ω → ZMod p) :
    diff A (n+1) f = delta A (diff A n f) := Function.iterate_succ_apply' _ _ _

theorem diff_delta (A : Ω → Ω) (n : ℕ) (f : Ω → ZMod p) :
    diff A n (delta A f) = diff A (n+1) f := Function.iterate_succ_apply _ _ _ |>.symm

theorem diff_comm {A B : Ω → Ω} (h : Function.Commute A B)
    (n m : ℕ) (f : Ω → ZMod p) :
    diff A n (diff B m f) = diff B m (diff A n f) := by
  have hd : Function.Commute (delta A (p := p)) (delta B) := by
    intro g
    funext x
    simp only [delta,h x]
    ring
  exact (hd.iterate_iterate n m) f

variable [Fintype Ω]

theorem cost_sub (f g : Ω → ZMod p) : cost (f-g) ≤ cost f + cost g := by
  rw [cost,cost,cost,← expect_add_distrib]
  exact expect_le_expect fun _ _ => nz_sub _ _

theorem cost_nn (f : Ω → ZMod p) : 0 ≤ cost f := expect_nonneg fun _ _ => nz_nn _

theorem cost_comp {A : Ω → Ω} (ha : Function.Bijective A) (f : Ω → ZMod p) :
    cost (f ∘ A) = cost f :=
  Fintype.expect_equiv (Equiv.ofBijective A ha) _ _ (fun _ => rfl)

theorem cost_delta {A : Ω → Ω} (ha : Function.Bijective A) (f : Ω → ZMod p) :
    cost (delta A f) ≤ 2 * cost f := by
  rw [two_mul]
  exact (cost_sub (f ∘ A) f).trans (by rw [cost_comp ha])

theorem cost_diff {A : Ω → Ω} (ha : Function.Bijective A) (n : ℕ) (f : Ω → ZMod p) :
    cost (diff A n f) ≤ 4^n * cost f := by
  induction n with
  | zero => simp [diff]
  | succ n ih =>
    rw [diff_succ,pow_succ]
    linarith only [cost_delta ha (diff A n f),ih,cost_nn (diff A n f)]

theorem cost_comp_delta {A B : Ω → Ω} (hb : Function.Bijective B) (f : Ω → ZMod p) :
    cost (delta (A ∘ B) f) ≤ cost (delta A f) + cost (delta B f) := by
  rw [← cost_comp hb (delta A f),cost,cost,cost,← expect_add_distrib]
  exact expect_le_expect fun x _ => nz_tri _ _ (f (B x))

omit [Fintype Ω] in
theorem commute_delta {A B : Ω → Ω} (hc : Function.Commute A B) (n : ℕ) (f : Ω → ZMod p) :
    diff B n (delta A f) = delta A (diff B n f) := (diff_comm hc 1 n f).symm

theorem diagonal_bound {A B : Ω → Ω} (ha : Function.Bijective A)
    (hb : Function.Bijective B) (hc : Function.Commute A B)
    (k n m : ℕ) (hk : n + m ≤ k + 1) (f : Ω → ZMod p) :
    cost (diff (A ∘ B) k f) ≤ 4^k * (cost (diff A n f) + cost (diff B m f)) := by
  induction k generalizing n m f
  all_goals
    by_cases hn : n = 0
    · subst n
      exact (cost_diff (ha.comp hb) _ f).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (cost_nn _)) (by positivity))
    by_cases hm : m = 0
    · subst m
      exact (cost_diff (ha.comp hb) _ f).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (cost_nn _)) (by positivity))
    try omega
  · rename_i k ih
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have ac : Function.Commute A (A ∘ B) := fun x => congrArg A (hc x)
    have bc : Function.Commute B (A ∘ B) := fun x => (hc (B x)).symm
    have ha' := ih n (m+1) (by omega) (delta A f)
    have hb' := ih (n+1) m (by omega) (delta B f)
    rw [diff_delta,commute_delta hc,commute_delta ac] at ha'
    rw [diff_delta,commute_delta hc.symm,commute_delta bc] at hb'
    change cost (delta A _) ≤ 4^k * (_ + cost (delta A _)) at ha'
    change cost (delta B _) ≤ 4^k * (cost (delta B _) + _) at hb'
    rw [diff_succ,pow_succ]
    apply (cost_comp_delta hb _).trans
    apply le_trans (add_le_add ha' hb')
    rw [← mul_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [cost_delta ha (diff B (m+1) f),cost_delta hb (diff A (n+1) f),
      cost_nn (diff A (n+1) f),cost_nn (diff B (m+1) f)]

end LinearTest.Star
