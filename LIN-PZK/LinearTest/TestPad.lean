import LinearTest.TestLimit
import LinearTest.AtomPad

/-! # Extending the original tests and marked color through G.1 (P §2.3)

Identity padding can only decrease normalized word error. The new atom
has color zero, giving a precise dilution factor for the original mass.
-/

noncomputable section
namespace LinearTest.Test
open Atom Words Finset Filter Parity
open scoped BigOperators Topology

section Finite
variable {I A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} [Nonempty (Pt r)] {t : ℕ}

theorem average_pad (p : ℕ) [Fact p.Prime] (k : ℕ) (Y : I → U r) (y : I)
    (v : Bits t → Test I) :
    average (fun i => padOld r k (Y i)) p y v ≤ average Y p y v := by
  apply expect_le_expect
  intro z _
  rw [← word_map]
  apply pow_le_pow_left₀ (HS.invariant.nonneg _ _)
  simpa only [map_one] using pad_dist k (word (orient Y) (compile p y (v z))) 1

omit [DecidableEq A] [Nonempty (Pt r)] in
private theorem count_pad {p : ℕ} [NeZero p] (r : A → ℕ) (k : ℕ) (f : A → ZMod p) :
    (univ.filter fun x : Pt (extend r k) => x.1.elim 0 f ≠ 0).card =
      (univ.filter fun x : Pt r => f x.1 ≠ 0).card := by
  rw [card_filter,card_filter,← Equiv.sum_comp (equivExtend r k),Fintype.sum_sum_type]
  change (∑ x : Pt r, if f x.1 ≠ 0 then 1 else 0) +
    (∑ _ : Fin k, if (0:ZMod p) ≠ 0 then 1 else 0) = _
  simp

omit [DecidableEq A] in
theorem failure_pad {p : ℕ} [NeZero p] (r : A → ℕ) [Nonempty (Pt r)] (k : ℕ)
    (f : A → ZMod p) :
    Atom.failure (liftColor (extend r k) (Option.elim · 0 f)) =
      Atom.failure (liftColor r f) * (N r / N (extend r k)) := by
  unfold Atom.failure liftColor N
  rw [count_pad,← mul_div_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end Finite

variable {A : ℕ → Type} [∀ i, Fintype (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Nonempty (Pt (r i))] {p : ℕ} [NeZero p]

theorem mass_pad_limit (k : ℕ → ℕ) (f : ∀ i, A i → ZMod p) {l : Filter ℕ}
    (hk : Tendsto (fun i => (k i:ℝ) / N (r i)) l (𝓝 0))
    (hm : ∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (r i) (f i))) :
    ∀ b : ℝ, b < 1/36 → ∀ᶠ i in l,
      b < Atom.failure (liftColor (extend (r i) (k i)) (fun a => Option.elim a 0 (f i))) := by
  intro b hb
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  have ht := (hk.const_add 1).const_mul b
  rw [add_zero,mul_one] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hbc),hm c hc] with i hi hi'
  have h := lt_trans hi hi'
  have hn := n_pos (r i)
  have hp : 0 < N (r i) + k i := add_pos_of_pos_of_nonneg hn (Nat.cast_nonneg _)
  have he : N (extend (r i) (k i)) = N (r i) + k i := by
    rw [N,N,card_extend,Nat.cast_add]
  rw [failure_pad,he,← mul_div_assoc,lt_div_iff₀ hp]
  have hu : (1 + (k i:ℝ) / N (r i)) * N (r i) = N (r i) + k i := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ hn.ne']
  have hw := mul_lt_mul_of_pos_right h hn
  rwa [mul_assoc,hu] at hw

end LinearTest.Test
