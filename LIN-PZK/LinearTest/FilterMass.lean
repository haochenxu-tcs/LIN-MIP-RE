import LinearTest.ReflectSL

/-!
# Marker mass along a finer filter

The extraction in `Test.sequence` works simultaneously for all sequences
with ordinary vanishing phase error. This also controls sequences whose
phase error tends to zero only along a filter containing all tails.
-/

namespace LinearTest.Test
open Filter
open scoped Topology

/-- Extend a statement about all approximate witnesses from ordinary
convergence to finer filters. The exact witnesses fill all indices not
selected by the diagonal argument. -/
theorem along_filter {X : ℕ → Type} {l : Filter ℕ} (hl : l ≤ atTop)
    (err : ∀ i, X i → ℝ) (P : ∀ i, X i → Prop)
    (x : ∀ i, X i) (hx : ∀ i, err i (x i) = 0)
    (hseq : ∀ z : ∀ i, X i, Tendsto (fun i => err i (z i)) atTop (𝓝 0) →
      ∀ᶠ i in atTop, P i (z i))
    (z : ∀ i, X i) (hz : Tendsto (fun i => err i (z i)) l (𝓝 0)) :
    ∀ᶠ i in l, P i (z i) := by
  classical
  by_contra hbad
  have hchoose (n : ℕ) : ∃ i, n ≤ i ∧ ¬ P i (z i) ∧
      dist (err i (z i)) 0 < 1 / ((n : ℝ) + 1) := by
    have hn := (eventually_ge_atTop n).filter_mono hl
    have he := Metric.tendsto_nhds.mp hz _ (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨i,hi,hin,hie⟩ := ((not_eventually.mp hbad).and_eventually (hn.and he)).exists
    exact ⟨i,hin,hi,hie⟩
  choose φ hφ hp he using hchoose
  let w (i : ℕ) := if i ∈ Set.range φ then z i else x i
  have hw : Tendsto (fun i => err i (w i)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε)
    filter_upwards [eventually_gt_atTop ((Finset.range N).sup φ)] with i hi
    by_cases h : i ∈ Set.range φ
    · rw [show w i = z i from if_pos h]
      obtain ⟨n,rfl⟩ := h
      have hn : N ≤ n := by
        by_contra! hlt
        exact not_le_of_gt hi (Finset.le_sup (f := φ) (Finset.mem_range.mpr hlt))
      exact (he n).trans (hN n hn)
    · rw [show w i = x i from if_neg h, hx, dist_self]
      exact hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hseq w hw)
  have ht := hN (φ N) (hφ N)
  rw [show w (φ N) = z (φ N) from if_pos (Set.mem_range_self N)] at ht
  exact hp N ht

theorem mass_filter {I : ℕ → Type} {p : ℕ} {A : ∀ i, ReflectSL.Native (I i) p}
    {y : ∀ i, I i} {l : Filter ℕ} (hl : l ≤ atTop)
    (hD : ∀ D : ∀ i, (A i).Mat,
      Tendsto (fun i => ReflectSL.phaseError (A i) (y i) (D i)) atTop (𝓝 0) →
      ∀ b : ℝ, b < 1 / 36 → ∀ᶠ i in atTop, b < (A i).mass (D i))
    (D : ∀ i, (A i).Mat)
    (h : Tendsto (fun i => ReflectSL.phaseError (A i) (y i) (D i)) l (𝓝 0))
    (b : ℝ) (hb : b < 1 / 36) :
    ∀ᶠ i in l, b < (A i).mass (D i) := by
  refine along_filter hl (fun i => ReflectSL.phaseError (A i) (y i))
    (fun i Z => b < (A i).mass Z) (fun i => ReflectSL.unitary (A i) (y i)) ?_
    (fun Z hZ => hD Z hZ b hb) D h
  intro i
  letI := (A i).finite
  letI := (A i).decEq
  exact HS.invariant.self _

end LinearTest.Test
