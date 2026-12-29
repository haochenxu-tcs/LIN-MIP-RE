import LinearTest.TestPoints

/-!
# Reading invariance of the phase color in P §2.3

For each required chart or external generator, add the singleton mask
(I − T)/2. Its support of failures is exactly the color disagreement set,
and a fixed positive tape mass suffices even as the tape length varies.
-/
noncomputable section
namespace LinearTest.Test
open Atom Words Finset Parity Filter
open scoped Classical BigOperators Topology

section Finite
variable {I A : Type} [Fintype A] {r : A → ℕ}
    {p : ℕ} [Fact p.Prime] {t : ℕ}

def colorGuard (w : W I) : Test I := .mask [(w,true)]
/-- Every exact commuting solution with the prescribed marker order
satisfies the additional compiled branch. -/
theorem colorGuard_honest {G : Type} [Group G] (Y : I → G) (y : I) (w : W I)
    (h₂ : (2 : ZMod p) ≠ 0) (hp : Y y ^ p = 1)
    (hc : Commute (word (orient Y) w) (Y y)) :
    word (orient Y) (compile p y (colorGuard w)) = 1 := by
  let a : ZMod p := 2⁻¹
  haveI : NeZero a := ⟨inv_ne_zero h₂⟩
  have ht : a.val + (-a).val = p := by
    rw [ZMod.val_neg_of_ne_zero,Nat.add_sub_of_le (ZMod.val_lt a).le]
  rw [word_eval]
  simp only [colorGuard,eval,Tag.polynomial,Tag.expand,ports,Tag.scaleTerms,List.map_cons,
    List.map_nil,List.cons_append,List.nil_append,List.prod_cons,List.prod_nil,mul_one,
    one_mul,Character.sign,if_true,mul_neg,MonoidHom.id_apply,inv_one]
  rw [(hc.pow_right _).eq, mul_inv_cancel_right, ← pow_add, ht, hp]


def colorLoss (S : I → Equiv.Perm (Pt r)) (f : A → ZMod p) (w : W I) : ℝ :=
  ((univ.filter fun x : Pt r =>
    liftColor r f (word (orient S) w x) ≠ liftColor r f x).card : ℝ) / Fintype.card (Pt r)

theorem pointLoss_colorGuard (h₂ : (2 : ZMod p) ≠ 0) (u : W I → Bool)
    (S : I → Equiv.Perm (Pt r)) (f : A → ZMod p) (w : W I) :
    pointLoss u S f (colorGuard w) = colorLoss S f w := by
  unfold colorGuard colorLoss
  rw [pointLoss, Atom.failure]
  congr 2
  symm
  apply card_bijective (fun x => word (orient S) w x) (word (orient S) w).bijective
  intro x
  simp [queries, Character.observed, Character.sign, h₂, ← sub_eq_add_neg, sub_eq_zero]

def guardProb (v : Bits t → Test I) (w : W I) : ℝ :=
  𝔼 z, if v z = colorGuard w then (1 : ℝ) else 0

theorem colorGuard_bound (h₂ : (2 : ZMod p) ≠ 0) (u : W I → Bool) (v : Bits t → Test I)
    (S : I → Equiv.Perm (Pt r)) (f : A → ZMod p) (w : W I) :
    guardProb v w * colorLoss S f w ≤ 𝔼 z, pointLoss u S f (v z) := by
  rw [guardProb, expect_mul]
  apply expect_le_expect
  intro z _
  split
  · rename_i hz
    rw [one_mul,hz,pointLoss_colorGuard h₂]
  · rw [zero_mul]
    exact pointLoss_nn _ _ _ _

end Finite

theorem colorGuard_limit {p : ℕ} [Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    {I A : ℕ → Type} [∀ i, Fintype (A i)] {r : ∀ i, A i → ℕ}
    {t : ℕ → ℕ} {l : Filter ℕ}
    {u : ∀ i, W (I i) → Bool} {v : ∀ i, Bits (t i) → Test (I i)}
    {S : ∀ i, I i → Equiv.Perm (Pt (r i))} {f : ∀ i, A i → ZMod p}
    (w : ∀ i, W (I i)) {c : ℝ} (hc : 0 < c)
    (hguard : ∀ i, c ≤ guardProb (v i) (w i))
    (h : Tendsto (fun i => 𝔼 z, pointLoss (u i) (S i) (f i) (v i z)) l (𝓝 0)) :
    Tendsto (fun i => colorLoss (S i) (f i) (w i)) l (𝓝 0) := by
  have hb := h.div_const c
  rw [zero_div] at hb
  have nn (i : ℕ) : 0 ≤ colorLoss (S i) (f i) (w i) := by unfold colorLoss; positivity
  refine squeeze_zero nn (fun i => (le_div_iff₀ hc).mpr ?_) hb
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (hguard i) (nn i)).trans
    (colorGuard_bound h₂ (u i) (v i) (S i) (f i) (w i))

end LinearTest.Test
