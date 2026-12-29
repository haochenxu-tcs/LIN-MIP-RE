import Advance.RankExpand

/-! Select the family parameter and the power at the same time. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Filter
open scoped Topology
variable {U : Ultrafilter ℕ} {L : ℕ → ℕ} {a : ℕ → ℝ}

/-- A vanishing positive family parameter below the spectral threshold.
Only the eventual exponential bound requires discarding exceptional indices. -/
theorem rank_schedule (hu : (U : Filter ℕ) ≤ atTop)
    (hL : Tendsto L (U : Filter ℕ) atTop)
    (ha : Tendsto a (U : Filter ℕ) (𝓝 0)) (hk : 0 < κ) :
    ∃ (b : ℕ → ℕ) (η : ℕ → ℝ), Tendsto b (U : Filter ℕ) atTop ∧
      (∀ i, b i ≤ L i) ∧ (∀ i, 0 < η i) ∧ (∀ i, η i ≤ κ/4096) ∧
      Tendsto η (U : Filter ℕ) (𝓝 0) ∧
      Tendsto (fun i => (b i : ℝ)^2 * η i) (U : Filter ℕ) (𝓝 0) ∧
      ∀ᶠ i in (U : Filter ℕ), 9 * a i ≤ Real.exp (-((η i)^4)⁻¹) := by
  classical
  let r (m : ℕ) := 1 / ((m:ℝ)+1)
  have hr (m : ℕ) : 0 < r m := by unfold r;positivity
  let s (m : ℕ) := r m ^ 4 * (κ/4096)
  let Q (i m : ℕ) := 9 * a i ≤ Real.exp (-((s m)^4)⁻¹)
  have hq (m) : ∀ᶠ i in (U : Filter ℕ), Q i m := by
    have ht : Tendsto (fun i => 9*a i) (U : Filter ℕ) (𝓝 0) := by
      simpa only [mul_zero] using ha.const_mul (9:ℝ)
    exact ht.eventually_le_const (Real.exp_pos _)
  let b (i : ℕ) := Nat.findGreatest (Q i) (min i (L i))
  have he (m : ℕ) : ∀ᶠ i in (U : Filter ℕ), Q i (b i) ∧ m ≤ b i := by
    filter_upwards [hq m,hu (eventually_ge_atTop m),hL.eventually (eventually_ge_atTop m)]
      with i hi hm hmi
    exact ⟨Nat.findGreatest_spec (le_min hm hmi) hi,
      Nat.le_findGreatest (P:=Q i) (le_min hm hmi) hi⟩
  have hb : Tendsto b (U : Filter ℕ) atTop :=
    tendsto_atTop.mpr fun m => (he m).mono fun _ h => h.2
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨b,s ∘ b,hb,fun i => Nat.findGreatest_le _ |>.trans (min_le_right _ _),
    fun i => ?_,fun i => ?_,?_,?_,(he 0).mono fun _ h => h.1⟩
  · change 0 < r (b i) ^ 4 * (κ/4096)
    have := hr (b i)
    positivity
  · change r (b i) ^ 4 * (κ/4096) ≤ _
    have hh : r (b i) ≤ 1 := by
      unfold r
      rw [div_le_iff₀ (by positivity)]
      simp
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hr _).le hh)
  · simpa only [s,Function.comp_def,zero_pow (by decide : 4 ≠ 0),zero_mul] using
      ((ht.comp hb).pow 4).mul_const (κ/4096)
  · have ht' : Tendsto (fun i => r (b i)^2 * (κ/4096)) (U : Filter ℕ) (𝓝 0) := by
      simpa only [Function.comp_def,zero_pow (by decide : 2 ≠ 0),zero_mul] using
        ((ht.comp hb).pow 2).mul_const (κ/4096)
    refine squeeze_zero (fun i => ?_) (fun i => ?_) ht'
    · change 0 ≤ (b i : ℝ)^2 * (r (b i)^4 * (κ/4096))
      positivity
    · have hh : (b i : ℝ) * r (b i) ≤ 1 := by
        unfold r
        rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
        simp
      have ht' := pow_le_one₀ (mul_nonneg (Nat.cast_nonneg (b i)) (hr _).le) hh (n:=2)
      change (b i : ℝ)^2 * (r (b i)^4 * (κ/4096)) ≤ r (b i)^2 * (κ/4096)
      linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ r (b i)^2*κ by positivity)]

end LinearTest.Internal.Improvement
