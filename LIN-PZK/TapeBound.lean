import Resources

/-!
## Enumeration bound, including all short inputs

A single integral coefficient bounds the number of full random tapes and
the two question alphabets, padded to binary strings. The three exceptional
inputs are covered explicitly.
-/

namespace PZK
variable {F : Family}

/-- Even enumerating all binary words of the maximum cost on the given
input has linear size, with a coefficient depending on the verifier. -/
theorem Sharp.all_words (h : Sharp F) :
    ∃ C : ℕ, ∀ x, 2 ^ cost (F x) ≤ C * (x.length + 1) := by
  obtain ⟨D,hD⟩ := h.length
  obtain ⟨c,hc⟩ := exists_nat_gt ((2 : ℝ)^D)
  let C := max (max c (2 ^ cost (F []))) (max (2 ^ cost (F [false])) (2 ^ cost (F [true])))
  refine ⟨C, fun x => ?_⟩
  by_cases hx : 2 ≤ x.length
  · have h₁ : (cost (F x) : ℝ) ≤ bits x.length + D := by
      apply (hD x hx).trans
      unfold sharp
      exact add_le_add (sub_le_self _ (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (bits_one hx))) le_rfl
    have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h₁
    have hn : 0 < (x.length : ℝ) := by exact_mod_cast (by omega : 0 < x.length)
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), bits,
      Real.rpow_logb (by norm_num) (by norm_num) hn, mul_comm] at h₂
    have hb : 2 ^ cost (F x) ≤ c * x.length := by
      exact_mod_cast h₂.trans (mul_le_mul_of_nonneg_right hc.le hn.le)
    exact hb.trans (Nat.mul_le_mul (by unfold C; omega) (by omega))
  · apply le_trans _ (Nat.le_mul_of_pos_right C (Nat.succ_pos x.length))
    have hlen : x.length = 0 ∨ x.length = 1 := by omega
    rcases hlen with hz | ho
    · rw [List.length_eq_zero_iff.mp hz]
      unfold C
      omega
    · obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp ho
      cases b <;> unfold C <;> omega

/-- Enumerating just the original row tapes. -/
theorem Sharp.polynomial (h : Sharp F) :
    ∃ C : ℕ, ∀ x, 2 ^ (F x).tape ≤ C * (x.length + 1) := by
  obtain ⟨C,hC⟩ := h.all_words
  refine ⟨C, fun x => le_trans ?_ (hC x)⟩
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right _ 2).trans (le_max_right _ _))

end PZK
