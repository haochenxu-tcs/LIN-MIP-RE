import LinearTest.AtomCore

/-!
# From simultaneous sign approximation to heavy pairs (P §2.3, E 6.3)

Each target atom admits at most one source whose mean squared error against
the chosen value is below one half. If that source has weight at most half
of the row, the other sources already account for half its mass or more.
This argument also applies to the transpose and requires no lower bound on
atom weights. All sums are in units of rank.
-/
noncomputable section
namespace LinearTest.Atom
open Finset
open scoped BigOperators Classical
variable {A : Type} [Fintype A] [DecidableEq A]

theorem sign_average (a b : A) :
    (𝔼 s : A → Bool, ‖signs s a - signs s b‖^2) = if a = b then 0 else 2 := by
  by_cases h : a = b
  · simp [h]
  rw [if_neg h]
  let τ (s : A → Bool) : A → Bool := fun i => if i = a then !(s i) else s i
  have hi : Function.Involutive τ := by
    intro s
    funext i
    by_cases hi : i = a <;> simp [τ,hi]
  let F (s : A → Bool) := ‖signs s a - signs s b‖^2
  have he : (𝔼 s, F (τ s)) = 𝔼 s, F s :=
    Fintype.expect_equiv (hi.toPerm τ) _ F (fun _ => rfl)
  have hp : (𝔼 s, (F (τ s) + F s)) = 4 := by
    rw [← Fintype.expect_const (ι := A → Bool) (4 : ℝ)]
    apply expect_congr rfl
    intro s _
    have hn : ‖(-1 : ℂ) - 1‖ = 2 := by rw [norm_sub_rev]; norm_num
    cases ha : s a <;> cases hb : s b <;> norm_num [F, signs, τ, ha, hb, Ne.symm h, hn]
  rw [expect_add_distrib,he] at hp
  change (𝔼 s, F s) = 2
  linarith only [hp]

private theorem pair_separation (g : (A → Bool) → ℂ) {a b : A} (h : a ≠ b) :
    1 ≤ (𝔼 s, ‖signs s a - g s‖^2) + (𝔼 s, ‖signs s b - g s‖^2) := by
  have he (s : A → Bool) :
      ‖signs s a - signs s b‖^2 ≤ 2 * (‖signs s a - g s‖^2 + ‖signs s b - g s‖^2) := by
    have hh := norm_sub_le (signs s a - g s) (signs s b - g s)
    rw [sub_sub_sub_cancel_right] at hh
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
      sq_nonneg (‖signs s a - g s‖ - ‖signs s b - g s‖)]
  have hp := expect_le_expect (s := univ) (fun s _ => he s)
  rw [sign_average, if_neg h, ← mul_expect, expect_add_distrib] at hp
  linarith only [hp]

private theorem light_bound (w d : A → ℝ) {R : ℝ} (hw : ∀ a, 0 ≤ w a)
    (hr : ∑ a, w a = R) (hd : ∀ a, 0 ≤ d a)
    (hs : ∀ a b, a ≠ b → 1 ≤ d a + d b) :
    (∑ a, if R < 2*w a then 0 else w a) ≤ 4 * ∑ a, w a * d a := by
  let l (a : A) : ℝ := if R < 2*w a then 0 else w a
  have hl (a) : l a ≤ w a := by unfold l; split; exact hw a; exact le_rfl
  have hhigh (a) (h : 1/2 ≤ d a) : w a ≤ 2 * (w a * d a) := by
    linarith only [mul_le_mul_of_nonneg_left h (hw a)]
  by_cases hall : ∀ a, 1/2 ≤ d a
  · rw [mul_sum]
    exact sum_le_sum fun a _ => (hl a).trans (by linarith only [hhigh a (hall a),hw a])
  push_neg at hall
  obtain ⟨a,ha⟩ := hall
  let S := univ.erase a
  have hlo : l a ≤ ∑ b ∈ S, w b := by
    have hx : w a + ∑ b ∈ S, w b = R := (add_sum_erase univ w (mem_univ a)).trans hr
    unfold l
    split
    · exact sum_nonneg fun b _ => hw b
    · linarith
  have hrest : (∑ b ∈ S, w b) ≤ 2 * ∑ b ∈ S, w b * d b := by
    rw [mul_sum]
    exact sum_le_sum fun b hb => hhigh b (by
      linarith only [hs b a (mem_erase.mp hb).1, ha])
  change (∑ b, l b) ≤ _
  rw [← add_sum_erase univ l (mem_univ a), ← add_sum_erase univ (fun b => w b * d b) (mem_univ a)]
  linarith only [hlo,hrest,sum_le_sum (s := S) (fun b _ => hl b),mul_nonneg (hw a) (hd a)]

variable {r : A → ℕ} {m : A → A → ℝ} {ε δ : ℝ}

theorem row_loss (h : Coupling r m) (hf : ∀ s : A → Bool, ∃ g, Cost m (signs s) g ≤ ε) :
    (∑ b, ∑ a, if (r b : ℝ) < 2 * m b a then 0 else m b a) ≤ 4 * ε := by
  choose g hg using hf
  have he := expect_le_expect (s := univ) fun s _ => hg s
  simp only [Cost,expect_sum_comm,← mul_expect,Fintype.expect_const] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun b _ => light_bound (m b) _ (h.nn b) (h.row b)
    (fun a => expect_nonneg fun s _ => sq_nonneg _) ?_
  exact fun _ _ h => pair_separation (fun s => g s b) h

theorem lost_le (h : Coupling r m)
    (hf : ∀ s : A → Bool, ∃ g, Cost m (signs s) g ≤ ε)
    (hb : ∀ s : A → Bool, ∃ g, Cost (flip m) (signs s) g ≤ δ) :
    lost r m ≤ 4 * (ε + δ) := by
  have ht : Coupling r (flip m) := ⟨fun b a => h.nn a b, h.col, h.row⟩
  have hh := row_loss ht hb
  rw [sum_comm] at hh
  rw [mul_add]
  refine le_trans ?_ (add_le_add (row_loss h hf) hh)
  unfold lost
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases hr : (r b : ℝ) < 2 * m b a <;>
    by_cases hc : (r a : ℝ) < 2 * m b a <;>
      simp [Hit,flip,hr,hc,h.nn b a]

end LinearTest.Atom
