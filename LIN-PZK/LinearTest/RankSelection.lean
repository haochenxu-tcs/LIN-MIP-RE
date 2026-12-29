import LinearTest.BitLimit

/-! # Averaging before conditioning on a signal rank (P §5)

Different ranks can use different finite groups and different charts. Only
the mixture of their point laws is required to be dominated. The selected
rank can have arbitrarily small positive probability. -/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv Parity Finset
open scoped BigOperators Classical

variable {I M J E A R T : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {r : A → ℕ} {p : ℕ} [Fact p.Prime]
    {X B : I → Type} [∀ i, Fintype (X i)] [∀ i, CommGroup (B i)]
    (w : I → ℝ) (D : ∀ i, X i → Patch (Atom.Pt r) (B i) p)
    {C : ℝ}

def MixtureCoverage (C : ℝ) : Prop :=
  ∀ a : Atom.Pt r, (∑ i, w i * (𝔼 x, 𝔼 j, if (D i x).link j = a then (1:ℝ) else 0)) ≤
    C / Fintype.card (Atom.Pt r)

theorem mixture_bound (hc : MixtureCoverage w D C) (F : Atom.Pt r → ZMod p) :
    (∑ i, w i * (𝔼 x, (ham (F ∘ (D i x).link) 0 : ℝ) / (D i x).size)) ≤ C * Atom.failure F := by
  let s := univ.filter fun a => F a ≠ 0
  have hid (i : I) (x : X i) : (ham (F ∘ (D i x).link) 0 : ℝ) / (D i x).size =
      ∑ a ∈ s, 𝔼 j, if (D i x).link j = a then (1:ℝ) else 0 := by
    rw [← expect_sum_comm]
    simp only [sum_ite_eq,Fintype.expect_eq_sum_div_card,Fintype.card_fin,s,mem_filter,
      mem_univ,true_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one,ham,
      Function.comp_apply,Pi.zero_apply]
    congr 1
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    ext j
    simp
  simp only [hid,expect_sum_comm,mul_sum]
  rw [sum_comm]
  have he := sum_le_sum (s := s) (fun a _ => hc a)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm (s.card:ℝ) C, mul_div_assoc] at he
  exact he

variable (S : Name M J E → Perm (Atom.Pt r)) (f : A → ZMod p)
    (u : Test.W (Name M J E) → Bool)

theorem mixed_weight (hc : MixtureCoverage w D C) (q : Probe M J) (z : Bits q.k) :
    (∑ i, w i * (𝔼 x, weight S f q (D i x) z)) ≤ C * trial S f u q z := by
  by_cases ha : q.accept z = true
  · simp [weight,trial,emit,ha,Test.pointLoss,Atom.ham,Atom.moved,Words.word]
  · simp only [weight,trial,emit,if_neg ha,Test.pointLoss]
    exact mixture_bound w D hc _

theorem support_choice (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (a : I → ℝ) {b : ℝ} (h : ∑ i, w i * a i ≤ b) :
    ∃ i, 0 < w i ∧ a i ≤ b := by
  by_contra! hn
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, w i ≠ 0 by rw [ht];norm_num)
  have hj' := lt_of_le_of_ne (hw j) (Ne.symm hj)
  have he : ∑ i, w i * b < ∑ i, w i * a i := by
    apply sum_lt_sum
    · intro i _
      rcases (hw i).eq_or_lt with hi|hi
      · simp [← hi]
      · exact mul_le_mul_of_nonneg_left (hn i hi).le hi.le
    · exact ⟨j,mem_univ j,mul_lt_mul_of_pos_left (hn j hj') hj'⟩
  rw [← sum_mul,ht,one_mul] at he
  exact (not_lt_of_ge h) he

variable [Fintype R] [Fintype T] (Q : R → Probe M J) (v : T → Test (Name M J E))

def rankWeight (i : I) : ℝ :=
  𝔼 a, 𝔼 x, 𝔼 z, weight S f (Q a) (D i x) z

theorem select_rank (hc : MixtureCoverage w D C) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hC : 0 ≤ C) {c : ℝ} (hdom : Dominates p Q v c) (extra : I → ℝ) :
    ∃ i, 0 < w i ∧ rankWeight D S f Q i + extra i ≤
      C * (c * (𝔼 t, Test.pointLoss u S f (v t))) + ∑ j, w j * extra j := by
  apply support_choice w hw ht
  simp only [mul_add,sum_add_distrib]
  refine add_le_add ?_ le_rfl
  have hm : (∑ i, w i * rankWeight D S f Q i) ≤ C * (𝔼 a, 𝔼 z, trial S f u (Q a) z) := by
    have he (i : I) : rankWeight D S f Q i =
        𝔼 a, 𝔼 z, 𝔼 x, weight S f (Q a) (D i x) z := by
      unfold rankWeight
      exact expect_congr rfl (fun a _ => by rw [expect_comm])
    simp only [he,mul_expect,← expect_sum_comm]
    refine expect_le_expect fun a _ => expect_le_expect fun z _ => ?_
    simpa only [mul_expect] using mixed_weight w D S f u hc (Q a) z
  exact hm.trans (mul_le_mul_of_nonneg_left
    (dominated p Q v hdom (Test.pointLoss u S f) (Test.pointLoss_nn _ _ _)) hC)

end LinearTest.BitGame
