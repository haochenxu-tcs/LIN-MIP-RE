import LinearTest.BitDecode

/-!
# From global sampled masks to ordinary chart rejection probabilities

The comparison maps may have arbitrary overlaps and varying numbers of
local points. A bound on the probability of landing at any one global point
is sufficient. The bit tuple is uniform at each arity, including arity zero.
-/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv Parity Finset
open scoped BigOperators Classical

variable {M J E X Ω B A R : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]
  [Fintype X] [Fintype R]

section Weights
variable [Fintype Ω] (D : X → Patch Ω B p) (C : ℝ)

def Coverage : Prop :=
  ∀ a : Ω, (𝔼 x, 𝔼 i, if (D x).link i = a then (1:ℝ) else 0) ≤ C / Fintype.card Ω

theorem cover_bound (h : Coverage D C) (F : Ω → ZMod p) :
    (𝔼 x, (ham (F ∘ (D x).link) 0 : ℝ) / (D x).size) ≤ C * Atom.failure F := by
  let s := univ.filter fun a => F a ≠ 0
  have hid (x : X) : (ham (F ∘ (D x).link) 0 : ℝ) / (D x).size =
      ∑ a ∈ s, 𝔼 i, if (D x).link i = a then (1:ℝ) else 0 := by
    rw [← expect_sum_comm]
    simp only [sum_ite_eq, Fintype.expect_eq_sum_div_card, Fintype.card_fin, s,mem_filter,
      mem_univ,true_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one,ham,
      Function.comp_apply,Pi.zero_apply]
    congr 1
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    ext i
    simp
  simp only [hid,expect_sum_comm]
  have he := sum_le_sum (s := s) (fun a _ => h a)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm (s.card:ℝ) C, mul_div_assoc] at he
  exact he

end Weights

variable [Fintype A] [DecidableEq A] {r : A → ℕ}
  (n : ℕ) (D : X → Patch (Atom.Pt r) B p) (Y : M → Perm X) (label : J → X → B)
  (S : Name M J E → Perm (Atom.Pt r)) (f : A → ZMod p)
  (useRaw : Test.W (Name M J E) → Bool) (q : Probe M J) {C δ : ℝ}

def trial (z : Bits q.k) := Test.pointLoss useRaw S f (emit p (.query q.u q.accept z))

theorem weight_le (hc : Coverage D C) (z : Bits q.k) :
    (𝔼 x, weight S f q (D x) z) ≤ C * trial S f useRaw q z := by
  by_cases ha : q.accept z = true
  · simp [weight,trial,emit,ha,Test.pointLoss,Atom.ham,Atom.moved,Words.word]
  · simp only [weight,trial,emit,if_neg ha,Test.pointLoss]
    exact cover_bound D C hc _

theorem mean_weight (hc : Coverage D C) :
    (𝔼 x, 𝔼 z, weight S f q (D x) z) ≤ C * (𝔼 z, trial S f useRaw q z) := by
  rw [expect_comm,mul_expect]
  exact expect_le_expect fun z _ => weight_le D S f useRaw q hc z

def discrepancy : ℝ := 𝔼 x, mismatch n D Y q x
def displacement : ℝ := 𝔼 x, transport D Y label S q x
def repairMean : ℝ := 𝔼 x, repair (D x) (Atom.liftColor r f)

variable [Fintype B] (hB : ∀ a : B, a*a=1) (h2 : (2 : ZMod p) ≠ 0)
  (hd : δ ≤ 1) (hc : Coverage D C)
  (hsize : ∀ x, 0 < (D x).size) (hrel : ∀ x, δ * (D x).size ≤ (D x).d)
  (hC : ∀ x, Invariant (pull _ (D x).τ) (D x).code)
  (hmin : ∀ x, Minimum (D x).code (D x).d)
  (hg : ∀ x, (D x).g ∈ (D x).code) (hne : ∀ x, (D x).g ≠ 0)

include hB h2 hd hc hsize hrel hC hmin hg hne

theorem mean_bound (hk : q.k ≤ n) :
    δ * (𝔼 x, reject Y (table n D label) q x) ≤
      2^n * (C * (𝔼 z, trial S f useRaw q z) +
        (repairMean D f + displacement D Y label S q)) + discrepancy n D Y q := by
  have h := expect_le_expect (s := univ) (fun x _ =>
    local_bound n D Y label S f q x hB h2 hd (hsize x) (hrel x) (hC x) (hmin x) (hg x) (hne x) hk)
  simp only [← mul_expect,expect_add_distrib] at h
  apply h.trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mean_weight D S f useRaw q hc) le_rfl) (by positivity)) le_rfl

theorem joint_mean [Nonempty R] (Q : R → Probe M J) (hk : ∀ a, (Q a).k ≤ n) :
    δ * (𝔼 a, 𝔼 x, reject Y (table n D label) (Q a) x) ≤
      2^n * (C * (𝔼 a, 𝔼 z, trial S f useRaw (Q a) z) +
        (repairMean D f + (𝔼 a, displacement D Y label S (Q a)))) +
      (𝔼 a, discrepancy n D Y (Q a)) := by
  have h := expect_le_expect (s := univ) (fun a _ =>
    mean_bound n D Y label S f useRaw (Q a) hB h2 hd hc hsize hrel hC hmin hg hne (hk a))
  simpa only [← mul_expect,expect_add_distrib,Fintype.expect_const] using h

end LinearTest.BitGame
