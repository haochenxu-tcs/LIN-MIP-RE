import LinearTest.DecompLocal
import LinearTest.SlowPower
import Mathlib.Algebra.BigOperators.Expect

/-! # Choosing one component for countably many error statistics -/
noncomputable section
namespace LinearTest.Decomp
open ExpanderMass Filter Equiv Finset
open scoped Classical Topology BigOperators

theorem choose_cell {X : Type} [Fintype X] [Nonempty X] (K : Finset (Set X))
    (hd : (↑K : Set (Set X)).PairwiseDisjoint id) (hne : ∀ A ∈ K, A.Nonempty)
    (hm : density (missing K) < 1/2) (f : X → ℝ) (hn : ∀ x, 0 ≤ f x) :
    ∃ A ∈ K, (𝔼 x : A, f x) ≤ 2 * (𝔼 x, f x) := by
  let V := K.biUnion points
  have hv : V = points (missing K)ᶜ := by
    ext x
    simp [V,missing]
  have hd' : (↑K : Set (Set X)).PairwiseDisjoint points := by
    intro A ha B hb hab
    exact disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (hd ha hb hab) (mem_points.mp hx) (mem_points.mp hy)
  have hk : K.Nonempty := by
    by_contra! he
    have hn' : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hem : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    norm_num [hem,missing,density,points,hn'] at hm
  have hn' : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (Fintype.card X : ℝ) ≤ 2 * V.card := by
    have h : 1/2 < density (missing K)ᶜ := by rw [density_compl]; linarith
    rw [density,← hv,lt_div_iff₀ hn'] at h
    all_goals linarith
  have hE : 0 ≤ (𝔼 x, f x) := expect_nonneg (fun x _ => hn x)
  have hs : (∑ A ∈ K, ∑ x ∈ points A, f x) ≤
      ∑ A ∈ K, 2 * (𝔼 x, f x) * (points A).card := by
    rw [← sum_biUnion hd',← mul_sum,← Nat.cast_sum,← card_biUnion hd']
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun i _ _ => hn i))
    have e : (∑ x, f x) = (𝔼 x, f x) * Fintype.card X := by
      rw [expect_eq_sum_div_card,card_univ,div_mul_cancel₀ _ hn'.ne']
    rw [e]
    exact (mul_le_mul_of_nonneg_left hw hE).trans_eq (by unfold V; ring)
  obtain ⟨A,hA,ha⟩ := exists_le_of_sum_le hk hs
  refine ⟨A,hA,?_⟩
  haveI : Nonempty A := (hne A hA).to_subtype
  rw [expect_eq_sum_div_card,card_univ,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have he : Fintype.card A = (points A).card := Fintype.card_subtype (· ∈ A)
  rw [he,← sum_subtype (points A) (fun _ => mem_points) f]
  exact ha

variable {J : Type} [Countable J] {X : ℕ → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] {l : Filter ℕ}

omit [∀ i, Nonempty (X i)] in
theorem aggregate (hl : l ≤ atTop)
    (F : J → ∀ i, X i → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ f : ∀ i, X i → ℝ, (∀ i x, 0 ≤ f i x) ∧
      Tendsto (fun i => 𝔼 x, f i x) l (𝓝 0) ∧
      ∀ j, ∀ᶠ i in l, ∀ x, F j i x ≤ f i x := by
  obtain ⟨u,hu⟩ := exists_injective_nat J
  let S := fun k : ℕ => ((Set.finite_Iic k).preimage hu.injOn).toFinset
  let f := fun k i (x : X i) => ∑ j ∈ S k, F j i x
  have hnn (k i) (x : X i) : 0 ≤ f k i x := sum_nonneg (fun j _ => hn j i x)
  have ht (k : ℕ) : Tendsto (fun i => 𝔼 x, f k i x) l (𝓝 0) := by
    unfold f
    simp_rw [expect_sum_comm]
    simpa only [sum_const_zero] using tendsto_finset_sum (S k) (fun j _ => hf j)
  let P := fun i k : ℕ => k = 0 ∨ (𝔼 x, f k i x) < 1 / (k : ℝ)
  let r := fun i : ℕ => Nat.findGreatest (P i) i
  have hr : Tendsto r l atTop := by
    apply tendsto_atTop.mpr
    intro k
    have ht' : ∀ᶠ i in l, k+1 ≤ i := hl (eventually_ge_atTop _)
    filter_upwards [ht',(ht (k+1)).eventually_lt_const
      (by positivity : (0 : ℝ) < 1/↑(k+1))] with i hi he
    exact (Nat.le_succ _).trans (Nat.le_findGreatest (P := P i) hi (Or.inr he))
  refine ⟨fun i => f (r i) i,fun i => hnn _ i,?_,?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun i => expect_nonneg (fun x _ => hnn _ i x))
      ?_ (tendsto_one_div_atTop_nhds_zero_nat.comp hr)
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    have hp : P i (r i) := Nat.findGreatest_spec (P := P i) (Nat.zero_le i) (Or.inl rfl)
    exact (hp.resolve_left (ne_of_gt hi)).le
  · intro j
    filter_upwards [hr.eventually (eventually_ge_atTop (u j))] with i hi
    intro x
    exact single_le_sum (f := fun j => F j i x) (fun j _ => hn j i x)
      (show j ∈ S (r i) by simpa [S] using hi)

set_option maxHeartbeats 600000 in
theorem select_cell (hl : l ≤ atTop) (K : ∀ i, Finset (Set (X i)))
    (hd : ∀ i, (↑(K i) : Set (Set (X i))).PairwiseDisjoint id)
    (hne : ∀ i A, A ∈ K i → A.Nonempty)
    (hm : Tendsto (fun i => density (missing (K i))) l (𝓝 0))
    (F : J → ∀ i, X i → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ A : ∀ i, Set (X i), (∀ i, (A i).Nonempty) ∧
      (∀ i, A i ∈ K i ∨ A i = Set.univ) ∧ (∀ᶠ i in l, A i ∈ K i) ∧
      ∀ j, Tendsto (fun i => 𝔼 x : A i, F j i x) l (𝓝 0) := by
  obtain ⟨f,hf₁,hf₂,hf₃⟩ := aggregate hl F hn hf
  have hw (i) : ∃ A : Set (X i), A.Nonempty ∧ (A ∈ K i ∨ A = Set.univ) ∧
      (density (missing (K i)) < 1/2 → A ∈ K i ∧ (𝔼 x : A, f i x) ≤ 2 * (𝔼 x, f i x)) := by
    by_cases h : density (missing (K i)) < 1/2
    · obtain ⟨A,ha,he⟩ := choose_cell _ (hd i) (hne i) h (f i) (hf₁ i)
      exact ⟨A,hne i A ha,Or.inl ha,fun _ => ⟨ha,he⟩⟩
    · exact ⟨Set.univ,Set.univ_nonempty,Or.inr rfl,fun he => (h he).elim⟩
  choose A ha hb hc using hw
  have he := hm.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  refine ⟨A,ha,hb,he.mono (fun i hi => (hc i hi).1),?_⟩
  intro j
  have ht := hf₂.const_mul (2:ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun i => expect_nonneg (fun x _ => hn j i x)) ?_ ht
  filter_upwards [he,hf₃ j] with i hi hi'
  exact (expect_le_expect (s := univ) (f := fun x : A i => F j i x) (g := fun x : A i => f i x) (fun x _ => hi' x)).trans (hc i hi).2

end LinearTest.Decomp
