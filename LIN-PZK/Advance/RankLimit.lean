import Advance.RankSchedule
import Advance.RankGap
import Advance.RankSchwarz

/-! Uniform approximation by the slowly iterated doubled walk
on the same ultrafilter and the same sequence of matrix domains. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Filter Center
open scoped Topology
variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ}
  {v : J × Bool → ∀ i, unitaryGroup (X i) ℂ}
  {b L : ℕ → ℕ} {a : ℕ → ℝ} {T : ∀ i, Matrix (X i) (X i) ℂ}

def WalkApprox (U : Ultrafilter ℕ) (u : J → ∀ i, unitaryGroup (X i) ℂ)
    (v : J × Bool → ∀ i, unitaryGroup (X i) ℂ) (b : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ℕ), ∀ A : Matrix (X i) (X i) ℂ,
    OpBound A 1 → delta ((lazyMatrix (fun j => v j i) ^ b i) A)
      ((lazyMatrix (fun j => u j i) ^ b i) A) ≤ ε

def WalkEdits (U : Ultrafilter ℕ) (u : J → ∀ i, unitaryGroup (X i) ℂ)
    (v : J × Bool → ∀ i, unitaryGroup (X i) ℂ) : Prop :=
  Tendsto (fun i => defect (fun j : J × Bool => u j.1 i) (fun j => v j i) 1)
    (U : Filter ℕ) (𝓝 0)

theorem rank_tuples [∀ i, Nonempty (X i)] (hu : (U : Filter ℕ) ≤ atTop)
    (hL : Tendsto L (U : Filter ℕ) atTop) (hk : 0 < κ)
    (ha : ∀ i, 0 < a i) (ht : Tendsto a (U : Filter ℕ) (𝓝 0))
    (h : ∀ i, Improved (fun j => u j i) κ (a i) (T i)) :
    ∃ (b : ℕ → ℕ) (v : J × Bool → ∀ i, unitaryGroup (X i) ℂ),
      Tendsto b (U : Filter ℕ) atTop ∧ (∀ i, b i ≤ L i) ∧
      (∀ i, RankPartition (fun j => v j i) (min κ 1)) ∧
      WalkEdits U u v ∧ WalkApprox U u v b := by
  let k := min κ 1
  have hk0 : 0 < k := lt_min hk zero_lt_one
  have hk1 : k ≤ 1 := min_le_right _ _
  obtain ⟨b,η,hb,hle,hη,hr,hηlim,hsmall,he⟩ := rank_schedule hu hL ht hk0
  have hex (i : ℕ) :
      ∃ w : J × Bool → unitaryGroup (X i) ℂ, RankPartition w k ∧
      (9 * a i ≤ Real.exp (-((η i)^4)⁻¹) →
        defect (fun j : J × Bool => u j.1 i) w 1 ≤ rankCost k * η i) := by
    by_cases hi : 9 * a i ≤ Real.exp (-((η i)^4)⁻¹)
    · obtain ⟨w,hw,hc⟩ := rank_partition ((h i).lower_gap (min_le_left _ _)) hk0 hk1
        (ha i).le (hη i) (hr i) hi
      exact ⟨w,hw,fun _ => hc⟩
    · obtain ⟨w,hw⟩ := rank_fallback J (X i) hk0
      exact ⟨w,hw,fun hh => False.elim (hi hh)⟩
  choose w hw hc using hex
  refine ⟨b,fun j i => w i j,hb,hle,hw,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun i => rankCost k * η i) (U : Filter ℕ) (𝓝 0) by
        simpa only [mul_zero] using hηlim.const_mul (rankCost k))
    · exact Eventually.of_forall fun _ => defect_nonneg _ _ _
    · exact he.mono fun i hi => hc i hi
  · intro ε hε
    have hlim : Tendsto (fun i => (4*rankCost k)*((b i : ℝ)^2 * η i))
        (U : Filter ℕ) (𝓝 0) := by
      simpa only [mul_zero] using hsmall.const_mul (4 * rankCost k)
    filter_upwards [he,hlim.eventually_le_const (pow_pos hε 2)] with i hi hsmall'
    intro A hA
    have ht' := rank_power_edit (w i) (fun j : J × Bool => u j.1 i) hA (b i)
    rw [rank_double_walk (fun j => u j i)] at ht'
    apply le_of_sq_le_sq _ hε.le
    refine ht'.trans (le_trans ?_ hsmall')
    linarith only [mul_le_mul_of_nonneg_left (hc i hi) (sq_nonneg (b i : ℝ))]

end LinearTest.Internal.Improvement
