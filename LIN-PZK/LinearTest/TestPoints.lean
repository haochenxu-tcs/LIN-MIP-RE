import LinearTest.TestField

/-! # One error estimate for all three kinds of tests

Only raw words on the point-action alphabet are evaluated on points.
The Boolean selector can retain every raw word. Field tests are always
evaluated. The sampler and probability of each branch are unchanged. -/
noncomputable section
namespace LinearTest.Test
open Atom Words Finset Parity
open scoped Classical BigOperators

variable {I : Type} {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {Y : I → U r} {S : I → Equiv.Perm (Pt r)} {e δ : ℝ} {y : I}
  {p : ℕ} [Fact p.Prime] {f : A → ZMod p} {n L : ℕ}

def pointLoss (useRaw : W I → Bool) (S : I → Equiv.Perm (Pt r))
    (f : A → ZMod p) : Test I → ℝ
  | .raw w => if useRaw w then ham (word (orient S) w) else 0
  | .mask l => failure (Character.observed (liftColor r f) (queries S l))
  | .second a b => failure (Affine.delta (MonoidHom.id _) (word (orient S) a)
      (Affine.delta (MonoidHom.id _) (word (orient S) b) (liftColor r f)))

def reads (useRaw : W I → Bool) : Test I → List (W I)
  | .raw w => if useRaw w then [w] else []
  | .mask l => l.map Prod.fst
  | .second a b => [a,b]

def budget (p n : ℕ) (δ e : ℝ) : ℝ :=
  ((2:ℝ)^n + 4) * (p * (δ + 2 * ((n + 2 : ℝ) * e)))

theorem pointLoss_nn (u : W I → Bool) (S : I → Equiv.Perm (Pt r)) (f : A → ZMod p)
    (v : Test I) : 0 ≤ pointLoss u S f v := by
  cases v with
  | raw w => rw [pointLoss]; split; exact ham_nonneg _; exact le_rfl
  | mask l => rw [pointLoss, Atom.failure]; positivity
  | second a b => rw [pointLoss, Atom.failure]; positivity

private theorem field_le {x c t B : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (h : sep p * x ≤ (c + t)^2) (hb : t ≤ B) (e : ℝ) :
    min (sep p) 1 * x ≤ 4*c^2 + (5*e^2 + 2*B^2) := by
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hx).trans
  linarith only [h,pow_le_pow_left₀ ht hb 2,sq_nonneg (c-t),sq_nonneg c,sq_nonneg e]

variable [Nonempty (Pt r)]

theorem point_transfer (hy : HS.dist₂ (Y y) (phase (liftColor r f)) ≤ δ)
    (he : 0 ≤ e) (u : W I → Bool) (v : Test I) (hn : Bounded n L v)
    (h : ∀ w ∈ reads u v, wordOK Y S e w) :
    min (sep p) 1 * pointLoss u S f v ≤ 4 * HS.dist₂ (word (orient Y) (compile p y v)) 1 ^ 2 +
      (5*e^2 + 2*(budget p n δ e)^2) := by
  have hd := (HS.invariant.nonneg _ _).trans hy
  cases v with
  | raw w =>
    rw [pointLoss,compile]
    split
    next hu =>
      have hh := h w (by simp [reads,hu])
      apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (ham_nonneg _)).trans
      rw [one_mul]
      linarith only [Carries.moved_le hh,sq_nonneg (budget p n δ e)]
    next => rw [mul_zero]; positivity
  | mask l =>
    obtain ⟨hl,_⟩ := hn
    have ht := mask_transfer hy he l (S := S) (fun a ha => h a.1 (List.mem_map_of_mem ha))
    refine field_le (pointLoss_nn u S f (.mask l)) (by positivity) ht ?_ e
    unfold budget
    gcongr
    · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl).trans
        (le_add_of_nonneg_right (by norm_num))
    · exact (show (l.length:ℝ) ≤ n by exact_mod_cast hl).trans
        (le_add_of_nonneg_right (by norm_num))
  | second a b =>
    have ht := second_transfer hy he a b (h a (by simp [reads])) (h b (by simp [reads]))
    refine field_le (pointLoss_nn u S f (.second a b)) (by positivity) ht ?_ e
    unfold budget
    rw [← two_mul e]
    gcongr
    · exact le_add_of_nonneg_left (by positivity)
    · exact le_add_of_nonneg_left (by positivity)

def average {t : ℕ} (Y : I → U r) (p : ℕ) [Fact p.Prime] (y : I) (v : Bits t → Test I) :=
  𝔼 z, HS.dist₂ (word (orient Y) (compile p y (v z))) 1 ^ 2

theorem mean_transfer {t : ℕ} (hy : HS.dist₂ (Y y) (phase (liftColor r f)) ≤ δ)
    (he : 0 ≤ e) (u : W I → Bool) (v : Bits t → Test I) (hn : ∀ z, Bounded n L (v z))
    (h : ∀ z, ∀ w ∈ reads u (v z), wordOK Y S e w) :
    min (sep p) 1 * (𝔼 z, pointLoss u S f (v z)) ≤ 4 * average Y p y v +
      (5*e^2 + 2*(budget p n δ e)^2) := by
  have hh := expect_le_expect (s := univ) (fun z _ => point_transfer hy he u (v z) (hn z) (h z))
  rwa [expect_add_distrib, Fintype.expect_const,← mul_expect,← mul_expect] at hh

end LinearTest.Test
