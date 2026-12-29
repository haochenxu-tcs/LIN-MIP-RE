import LinearTest.BitMean

/-!
# Separate native offsets and chart reads (P §5, external addresses)

The native bit word may use a varying external label. On the decoded
chart the corresponding address is part of the bit name. Only the
internal word moves the chart point. The mask comparison pays the
largest discrepancy over the actual occurrences of the query.
-/
noncomputable section
namespace LinearTest.BitGame.ExternalPorts
open Character Equiv Parity Finset
open scoped BigOperators Classical

/-- Two descriptions of each occurrence with one common predicate.
The native probe specifies every group word actually sampled. -/
structure Access (M K J H : Type) where
  native : Probe M J
  internal : Fin native.k → Test.W K
  address : Fin native.k → H

variable {M K J H E X A B R : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]

def chart (q : Access M K J H) : Probe K (J × H) :=
  ⟨q.native.k, fun i => (q.internal i,(q.native.u i).2,q.address i), q.native.accept⟩

/-- Specialization to a fixed internal offset followed by a native
word representing the external access. -/
def via {k : ℕ} (u : Fin k → Test.W K × J × H) (accept : Bits k → Bool)
    (rename : Test.W K → Test.W M) (external : H → Test.W M) : Access M K J H :=
  ⟨⟨k, fun i => (rename (u i).1 ++ external (u i).2.2,(u i).2.1),accept⟩,
    fun i => (u i).1, fun i => (u i).2.2⟩

theorem chart_via {k : ℕ} (u : Fin k → Test.W K × J × H) (accept : Bits k → Bool)
    (rename : Test.W K → Test.W M) (external : H → Test.W M) :
    chart (via u accept rename external) = ⟨k,u,accept⟩ := rfl

variable {r : A → ℕ}
  (n : ℕ) (D : X → Patch (Atom.Pt r) B p) (Y : K → Perm X) (label : J × H → X → B)
  (S : Name M J E → Perm (Atom.Pt r)) (f : A → ZMod p) (q : Access M K J H) (x : X)

def shiftCount : ℕ :=
  univ.sup (fun i => ham (shift S q.native.u i ∘ (D x).link)
    ((D x).link ∘ (D x).τ ((labels Y label (chart q) x i)⁻¹)))

def transport : ℝ := (shiftCount D Y label S q x : ℝ) / (D x).size

private theorem normalize {k N d m : ℕ} {c : Bits k → ℕ} {δ : ℝ}
    (hN : 0 < N) (hd : δ * N ≤ d) (h : d ≤ (∑ z, c z) + 2^k*m) :
    δ ≤ 2^k * ((𝔼 z, (c z : ℝ) / N) + (m:ℝ) / N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : (2:ℝ)^k * (𝔼 z, (c z : ℝ) / N) = (∑ z, (c z : ℝ)) / N := by
    rw [sum_div]
    have ht : (2:ℝ)^k = Fintype.card (Bits k) := by simp [bit_card]
    rw [ht,Fintype.card_mul_expect]
  rw [mul_add,he,← mul_div_assoc,← add_div,le_div_iff₀ hn]
  exact hd.trans (by exact_mod_cast h)

theorem local_bound [Fintype B] (hB : ∀ a : B, a*a=1) (h2 : (2 : ZMod p) ≠ 0)
    {δ : ℝ} (hd : δ ≤ 1) (hsize : 0 < (D x).size) (hrel : δ * (D x).size ≤ (D x).d)
    (hC : Invariant (pull _ (D x).τ) (D x).code) (hmin : Minimum (D x).code (D x).d)
    (hg : (D x).g ∈ (D x).code) (hne : (D x).g ≠ 0) (hk : q.native.k ≤ n) :
    δ * reject Y (table n D label) (chart q) x ≤
      2^n * ((𝔼 z, weight S f q.native (D x) z) + (repair (D x) (Atom.liftColor r f) +
        transport D Y label S q x)) + mismatch n D Y (chart q) x := by
  have hn : 0 ≤ 𝔼 z, weight S f q.native (D x) z := expect_nonneg fun z _ => weight_nn _ _ _ _ _
  have hr : 0 ≤ repair (D x) (Atom.liftColor r f) := by unfold repair; positivity
  have ht : 0 ≤ transport D Y label S q x := by unfold transport; positivity
  unfold mismatch
  split
  next he =>
    rw [add_zero]
    let χ := chooseSign (p := p) (sig n (D x))
    let a : Fin q.native.k → B := labels Y label (chart q) x
    have hz : (fun i => table n D label ((chart q).u i).2 (target Y (chart q) x i)) = readBit χ ∘ a := by
      funext i
      rw [table,he]
      rfl
    rw [reject,hz]
    split
    · rw [mul_zero]; positivity
    next ha =>
      rw [mul_one]
      have h := predicate_pullback h2 hC hmin hg χ (chosen hB n (D x) hne) hk
        (D x).link (Atom.liftColor r f) a (shift S q.native.u) q.native.accept (shiftCount D Y label S q x)
        (fun i => le_sup (s := univ) (f := fun i => ham (shift S q.native.u i ∘ (D x).link)
          ((D x).link ∘ (D x).τ ((a i)⁻¹))) (mem_univ i))
      change ¬ q.native.accept (readBit χ ∘ a) = true at ha
      rw [if_neg ha] at h
      apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
        (add_nonneg hn (add_nonneg hr ht)))
      simpa only [weight_eq S f q.native _ a,repair,transport,Nat.cast_add,add_div] using
        normalize hsize hrel h
  · apply le_add_of_nonneg_of_le (by positivity)
    unfold reject
    split
    · norm_num
    · simpa using hd


variable [Fintype X] [Fintype R] [Nonempty R] {C δ : ℝ}

def displacement := 𝔼 x, transport D Y label S q x

variable [Fintype B] (hB : ∀ a : B, a*a=1) (h2 : (2 : ZMod p) ≠ 0)
  (hd : δ ≤ 1)
  (hsize : ∀ x, 0 < (D x).size) (hrel : ∀ x, δ * (D x).size ≤ (D x).d)
  (hC : ∀ x, Invariant (pull _ (D x).τ) (D x).code)
  (hmin : ∀ x, Minimum (D x).code (D x).d)
  (hg : ∀ x, (D x).g ∈ (D x).code) (hne : ∀ x, (D x).g ≠ 0)

include hB h2 hd hsize hrel hC hmin hg hne

/-- A bound directly in terms of the conditional native mask weight.
This form does not require a fixed bound on the density of a selected
rank class inside the whole point space. -/
theorem mean_local (hk : q.native.k ≤ n) :
    δ * (𝔼 x, reject Y (table n D label) (chart q) x) ≤
      2^n * ((𝔼 x, 𝔼 z, weight S f q.native (D x) z) +
        (repairMean D f + displacement D Y label S q)) + discrepancy n D Y (chart q) := by
  have h := expect_le_expect (s := univ) (fun x _ =>
    local_bound n D Y label S f q x hB h2 hd (hsize x) (hrel x) (hC x) (hmin x) (hg x) (hne x) hk)
  simpa only [← mul_expect,expect_add_distrib] using h

theorem joint_local (Q : R → Access M K J H) (hk : ∀ a, (Q a).native.k ≤ n) :
    δ * (𝔼 a, 𝔼 x, reject Y (table n D label) (chart (Q a)) x) ≤
      2^n * ((𝔼 a, 𝔼 x, 𝔼 z, weight S f (Q a).native (D x) z) +
        (repairMean D f + (𝔼 a, displacement D Y label S (Q a)))) +
      (𝔼 a, discrepancy n D Y (chart (Q a))) := by
  have h := expect_le_expect (s := univ) (fun a _ =>
    mean_local n D Y label S f (Q a) hB h2 hd hsize hrel hC hmin hg hne (hk a))
  simpa only [← mul_expect,expect_add_distrib,Fintype.expect_const] using h

variable [Fintype A] [DecidableEq A]

/-- Global form when there is an explicit coverage estimate. -/
theorem joint_mean (useRaw : Test.W (Name M J E) → Bool) (hc : Coverage D C)
    (Q : R → Access M K J H) (hk : ∀ a, (Q a).native.k ≤ n) :
    δ * (𝔼 a, 𝔼 x, reject Y (table n D label) (chart (Q a)) x) ≤
      2^n * (C * (𝔼 a, 𝔼 z, trial S f useRaw (Q a).native z) +
        (repairMean D f + (𝔼 a, displacement D Y label S (Q a)))) +
      (𝔼 a, discrepancy n D Y (chart (Q a))) := by
  apply (joint_local n D Y label S f hB h2 hd hsize hrel hC hmin hg hne Q hk).trans
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)) le_rfl
  rw [mul_expect]
  exact expect_le_expect fun a _ => mean_weight D S f useRaw (Q a).native hc

end LinearTest.BitGame.ExternalPorts
