import LinearTest.DecompComponent

/-! # Uniform, simultaneous accuracy on disjoint expanding components

Averages are taken with counting measure on vertices.  A component of
cardinality m receives weight m/|X|, independently of the number of parts.
The thinning argument applies to arbitrarily many countable tests.
-/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset
open scoped Classical Topology BigOperators

variable {X : Type} [Fintype X]

def mean (f : X → ℝ) (A : Set X) : ℝ := 𝔼 x : A, f x

def trim (K : Finset (Set X)) (f : X → ℝ) (δ : ℝ) :=
  K.filter (fun A => mean f A ≤ δ)

theorem weight_bound (K : Finset (Set X)) (hd : (↑K : Set (Set X)).PairwiseDisjoint id)
    (hn : ∀ A ∈ K, A.Nonempty) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    {δ : ℝ} (h : ∀ A ∈ K, δ ≤ mean f A) :
    δ * density (missing K)ᶜ ≤ 𝔼 x, f x := by
  have hv : K.biUnion points = points (missing K)ᶜ := by ext x; simp [missing]
  have hd' : (↑K : Set (Set X)).PairwiseDisjoint points := by
    intro A ha B hb hab
    exact disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (hd ha hb hab) (mem_points.mp hx) (mem_points.mp hy)
  rw [density,← hv,← mul_div_assoc,expect_eq_sum_div_card,card_univ]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (K.biUnion points))
    (fun x _ _ => hf x))
  rw [card_biUnion hd',Nat.cast_sum,mul_sum,sum_biUnion hd']
  apply sum_le_sum
  intro A hA
  letI : Nonempty A := (hn A hA).to_subtype
  have he : Fintype.card A = (points A).card := Fintype.card_subtype (· ∈ A)
  have ht := h A hA
  rw [mean,expect_eq_sum_div_card,card_univ,le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at ht
  rw [he,← sum_subtype (points A) (fun _ => mem_points) f] at ht
  exact ht

theorem trim_bound (K : Finset (Set X)) (hd : (↑K : Set (Set X)).PairwiseDisjoint id)
    (hn : ∀ A ∈ K, A.Nonempty) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) {δ : ℝ}
    (hδ : 0 < δ) (h : (𝔼 x, f x) ≤ δ^2) :
    density (missing (trim K f δ)) ≤ density (missing K) + δ := by
  let D := K.filter (fun A => δ < mean f A)
  have hs : D ⊆ K := filter_subset _ _
  have hb := weight_bound D (fun _ hx _ hy => hd (hs hx) (hs hy)) (fun A ha => hn A (hs ha))
    f hf (fun _ ha => (mem_filter.mp ha).2.le)
  have ht : density (missing D)ᶜ ≤ δ := by
    apply le_of_mul_le_mul_left _ hδ
    exact (hb.trans h).trans_eq (sq δ)
  refine (density_union_bound ?_).trans (add_le_add le_rfl ht)
  intro x hx
  apply or_iff_not_imp_left.mpr
  intro hk hd'
  apply hk
  intro A ha hx'
  have hA : mean f A ≤ δ := le_of_not_gt fun ht => hd' A (mem_filter.mpr ⟨ha,ht⟩) hx'
  exact hx A (mem_filter.mpr ⟨ha,hA⟩) hx'

section Sequence
variable {Y : ℕ → Type} [∀ i, Fintype (Y i)] {l : Filter ℕ}

def Uniform {D : ℕ → Type} (l : Filter ℕ) (f : ∀ i, D i → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ z, f i z < δ

theorem thin {J : Type} [Countable J] (hl : l ≤ atTop)
    (K : ∀ i, Finset (Set (Y i)))
    (hd : ∀ i, (↑(K i) : Set (Set (Y i))).PairwiseDisjoint id)
    (hne : ∀ i A, A ∈ K i → A.Nonempty)
    (hm : Tendsto (fun i => density (missing (K i))) l (𝓝 0))
    (F : J → ∀ i, Y i → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ L : ∀ i, Finset (Set (Y i)), (∀ i, L i ⊆ K i) ∧
      Tendsto (fun i => density (missing (L i))) l (𝓝 0) ∧
      ∀ j, Uniform l (fun i (A : ↥(L i)) => mean (F j i) A.val) := by
  obtain ⟨f,hnf,htf,hf'⟩ := aggregate hl F hn hf
  let ε := fun i => Real.sqrt (𝔼 x, f i x) + 1 / ((i : ℝ)+1)
  have hε : Tendsto ε l (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_add] using htf.sqrt.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl)
  have hp (i : ℕ) : 0 < ε i := by unfold ε; positivity
  have hb (i) : (𝔼 x, f i x) ≤ ε i ^ 2 := by
    have hs : 0 ≤ (𝔼 x, f i x) := expect_nonneg (fun x _ => hnf i x)
    refine le_trans (Real.sq_sqrt hs).symm.le ?_
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) _
  refine ⟨fun i => trim (K i) (f i) (ε i),fun _ => filter_subset _ _,?_,?_⟩
  · exact squeeze_zero (fun _ => density_nonneg _) (fun i =>
      trim_bound _ (hd i) (hne i) _ (hnf i) (hp i) (hb i)) (by simpa using hm.add hε)
  · intro j δ hδ
    filter_upwards [hf' j,hε.eventually_lt_const hδ] with i hi he
    intro A
    exact lt_of_le_of_lt (expect_le_expect (s := univ)
      (f := fun x : A.val => F j i x) (g := fun x : A.val => f i x)
      (fun x _ => hi x)) (((mem_filter.mp A.property).2 : mean (f i) A.val ≤ ε i).trans_lt he)

end Sequence
end LinearTest.Expand
