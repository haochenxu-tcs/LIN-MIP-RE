import Recovery.FrCosts

/-! Choosing ordinary subsequences without assuming the selected range
belongs to the original ultrafilter. All costs are fixed before selection. -/
noncomputable section
namespace LinearTest.Recovery
open Filter Finset
open scoped Classical Topology

theorem diagonal {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    (c : ℕ → ℕ → ℝ) (h : ∀ j, Tendsto (c j) l (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, Tendsto (c j ∘ φ) atTop (𝓝 0) := by
  have hp (n m : ℕ) : ∃ i ≥ m, ∀ j ∈ range (n+1), |c j i| < 1 / ((n:ℝ)+1) := by
    have he : ∀ᶠ i in l, ∀ j ∈ range (n+1), |c j i| < 1 / ((n:ℝ)+1) := by
      refine (eventually_all_finset _).mpr (fun j _ => ?_)
      exact (h j).abs.eventually_lt_const (by rw [abs_zero]; positivity)
    exact (((eventually_ge_atTop m).filter_mono hl).and he).exists
  choose a ha he using hp
  let φ : ℕ → ℕ := Nat.rec (a 0 0) (fun n i => a (n+1) (i+1))
  refine ⟨φ,strictMono_nat_of_lt_succ (fun n => ha (n+1) (φ n + 1)),fun j => ?_⟩
  have hlim : ∀ᶠ n in atTop, |(c j ∘ φ) n| ≤ 1 / ((n:ℝ)+1) := by
    filter_upwards [eventually_ge_atTop j] with n hn
    have hj : j ∈ range (n+1) := mem_range.mpr (by omega)
    cases n with
    | zero => exact (he 0 0 j hj).le
    | succ n => exact (he (n+1) (φ n+1) j hj).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => -(1 / ((n:ℝ)+1))) atTop (𝓝 0) by
      simpa only [neg_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.neg)
    tendsto_one_div_add_atTop_nhds_zero_nat (hlim.mono fun _ h' => (abs_le.mp h').1)
      (hlim.mono fun _ h' => (abs_le.mp h').2)

end LinearTest.Recovery
