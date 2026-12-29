import LinearTest.ChartD2
import LinearTest.ChartRank

/-! # Jointly selecting all fixed relations under arbitrary signal weights -/
noncomputable section
namespace LinearTest.BitGame.ExternalPorts
open Filter Equiv Hamming Finset ChartsRecovery Character Parity
open scoped Topology Classical BigOperators

variable {I : ℕ → Type} [∀ i, Fintype (I i)] {l : Filter ℕ}
    (w : ∀ i, I i → ℝ)

def weighted {J : Type} [Fintype J] (w f : J → ℝ) := ∑ j, w j * f j

theorem aggregate_weighted {W : Type} [Countable W] (hl : l ≤ atTop)
    (hw : ∀ i j, 0 ≤ w i j) (F : W → ∀ i, I i → ℝ)
    (hn : ∀ t i j, 0 ≤ F t i j)
    (hf : ∀ t, Tendsto (fun i => weighted (w i) (F t i)) l (𝓝 0)) :
    ∃ f : ∀ i, I i → ℝ, (∀ i j, 0 ≤ f i j) ∧
      Tendsto (fun i => weighted (w i) (f i)) l (𝓝 0) ∧
      ∀ t, ∀ᶠ i in l, ∀ j, F t i j ≤ f i j := by
  obtain ⟨u,hu⟩ := exists_injective_nat W
  let S k := ((Set.finite_Iic k).preimage hu.injOn).toFinset
  let f k i (j : I i) := ∑ t ∈ S k, F t i j
  have hnn k i (j : I i) : 0 ≤ f k i j := sum_nonneg fun t _ => hn _ _ _
  have ht (k) : Tendsto (fun i => weighted (w i) (f k i)) l (𝓝 0) := by
    have he i : weighted (w i) (f k i) = ∑ t ∈ S k, weighted (w i) (F t i) := by
      simp only [weighted,f,mul_sum]
      rw [sum_comm]
    simp_rw [he]
    simpa only [sum_const_zero] using tendsto_finset_sum (S k) (fun t _ => hf t)
  let P i (k : ℕ) := k = 0 ∨ weighted (w i) (f k i) < 1 / (k:ℝ)
  let r i := Nat.findGreatest (P i) i
  have hr : Tendsto r l atTop := by
    apply tendsto_atTop.mpr
    intro k
    have hi : ∀ᶠ i in l, k+1 ≤ i := hl (eventually_ge_atTop _)
    filter_upwards [hi,(ht (k+1)).eventually_lt_const
      (by positivity : (0:ℝ) < 1/↑(k+1))] with i hi he
    exact (Nat.le_succ _).trans (Nat.le_findGreatest (P := P i) hi (Or.inr he))
  refine ⟨fun i => f (r i) i,fun i => hnn _ i,?_,?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun i =>
      sum_nonneg (fun j _ => mul_nonneg (hw i j) (hnn _ i j))) ?_
        (tendsto_one_div_atTop_nhds_zero_nat.comp hr)
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    have hp : P i (r i) := Nat.findGreatest_spec (P := P i) (Nat.zero_le i) (Or.inl rfl)
    exact (hp.resolve_left (ne_of_gt hi)).le
  · intro t
    filter_upwards [hr.eventually (eventually_ge_atTop (u t))] with i hi
    intro j
    exact single_le_sum (f := fun t => F t i j) (fun _ _ => hn _ _ _)
      (show t ∈ S (r i) by simpa [S] using hi)

variable {K Γ : Type} [Fintype K] [Group Γ] (a : K → Γ) {X : ∀ i, I i → Type}
    [∀ i j, Fintype (X i j)] (Y : ∀ i j, K → Perm (X i j))

abbrev Law {K Γ : Type} [Group Γ] (a : K → Γ) :=
  {v : Test.W K // Words.word (Atom.orient a) v = 1}

def relCost {K Γ U : Type} [Group Γ] [Fintype U] {a : K → Γ}
    (v : Law a) (V : K → Perm U) : ℝ := d (Words.word (Atom.orient V) v.val) 1

theorem control_laws (hl : l ≤ atTop) (hw : ∀ i j, 0 ≤ w i j)
    (hr : ∀ v : Law a, Tendsto (fun i => weighted (w i) (fun j => relCost v (Y i j))) l (𝓝 0)) :
    ∃ f : ∀ i, I i → ℝ, (∀ i j, 0 ≤ f i j) ∧
      Tendsto (fun i => weighted (w i) (f i)) l (𝓝 0) ∧
      ∀ j : ∀ i, I i, Tendsto (fun i => f i (j i)) l (𝓝 0) →
        Laws a (fun i => Y i (j i)) l := by
  obtain ⟨f,hf,ht,h⟩ := aggregate_weighted w hl hw (fun v i j => relCost v (Y i j))
    (fun _ _ _ => invariant.nonneg ..) hr
  refine ⟨f,hf,ht,fun j hj v hv => ?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => invariant.nonneg ..)
    ((h ⟨v,hv⟩).mono fun i hi => hi (j i)) hj

end LinearTest.BitGame.ExternalPorts
