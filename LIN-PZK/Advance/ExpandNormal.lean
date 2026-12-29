import Advance.ExpandMatch

/-! # The matched component pairs carry asymptotically full mass -/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset
open scoped Classical Topology BigOperators

variable {Γ I : Type} [Fintype I] {a : I → Γ} {h : ℝ}

namespace Stage
variable {Y : Type} [Fintype Y] (s : Stage a h Y)

theorem missing_bound (U : Perm Y) (δ : ℝ) :
    density (s.missed U δ) ≤
      (density (missing s.K) + density (s.thin U δ)) +
      (density (missing s.K) + density (s.thin U⁻¹ δ)) := by
  let A := missing s.K ∪ s.thin U δ
  let B := missing s.K ∪ s.thin U⁻¹ δ
  have hx : s.missed U δ ⊆ A ∪ U ⁻¹' B := by
    intro x hx
    by_contra hn
    have h₁ : x ∉ A := fun hy => hn (Or.inl hy)
    have h₂ : U x ∉ B := fun hy => hn (Or.inr hy)
    have hn₁ : s.loc x ≠ none := fun he => h₁ (Or.inl ((s.omitted x).mp he))
    have hn₂ : s.loc (U x) ≠ none := fun he => h₂ (Or.inl ((s.omitted _).mp he))
    obtain ⟨W,hw⟩ := Option.ne_none_iff_exists'.mp hn₁
    obtain ⟨Z,hz⟩ := Option.ne_none_iff_exists'.mp hn₂
    have hw' := (s.location W x).mp hw
    have hz' := (s.location Z (U x)).mp hz
    apply hx
    refine ⟨W,Z,hw',hz',lt_of_not_ge ?_,lt_of_not_ge ?_⟩
    · intro h
      exact h₁ (Or.inr ⟨W,hw',by rwa [hz]⟩)
    · intro h
      exact h₂ (Or.inr ⟨Z,hz',by rwa [Perm.inv_apply_self,hw]⟩)
  have ha := density_union_bound hx
  rw [pull_perm] at ha
  exact ha.trans (add_le_add (density_union_bound (Set.Subset.rfl (s:=A)))
    (density_union_bound (Set.Subset.rfl (s:=B))))

end Stage

variable [Group Γ] {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}

namespace Tower

def Conjugates (T : Tower a h X l) (U : ∀ i, Perm (X i)) : Prop :=
  ∀ j, ∃ g, Near l (fun i => U i * (T.S i).π (a j)) (fun i => (T.S i).π g * U i)

def Normalizes (T : Tower a h X l) (U : ∀ i, Perm (X i)) : Prop :=
  T.Conjugates U ∧ T.Conjugates (fun i => (U i)⁻¹)

variable {T : Tower a h X l} {U : ∀ i, Perm (X i)} {δ : ℝ}

theorem Conjugates.small (hU : T.Conjugates U) (hh : 0 < h) (hp : 0 < δ) (hd : δ ≤ 1) :
    Tendsto (fun i => density ((T.S i).thin (U i) δ)) l (𝓝 0) := by
  choose v hv using hU
  have ht : Tendsto (fun i => ∑ j, d (U i * (T.S i).π (a j))
      ((T.S i).π (v j) * U i)) l (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun j _ =>
      (show Tendsto (fun i => d (U i * (T.S i).π (a j))
        ((T.S i).π (v j) * U i)) l (𝓝 0) from hv j))
  have ht' := ht.div_const (h * δ)
  rw [zero_div] at ht'
  refine squeeze_zero (fun _ => density_nonneg _) (fun i => ?_) ht'
  rw [le_div_iff₀ (mul_pos hh hp),mul_comm]
  exact (T.S i).directed (U i) v hh hd

theorem Normalizes.small (hU : T.Normalizes U) (hh : 0 < h) (hp : 0 < δ) (hd : δ ≤ 1) :
    Tendsto (fun i => density ((T.S i).missed (U i) δ)) l (𝓝 0) := by
  have ht := (T.cover.add (hU.1.small hh hp hd)).add (T.cover.add (hU.2.small hh hp hd))
  simp only [add_zero] at ht
  exact squeeze_zero (fun _ => density_nonneg _) (fun i => (T.S i).missing_bound (U i) δ) ht

/-- One tolerance works simultaneously for the whole finite control list.
Pair.right and Pair.left give uniqueness. Pair.sizes and transfer give both
relative coverages and the actual common-part bijection. -/
theorem matching (T : Tower a h X l) {D : Type} [Fintype D] (V : D → ∀ i, Perm (X i))
    (hv : ∀ j, T.Normalizes (V j)) (hh : 0 < h) (hl : l ≤ atTop) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0) ∧
      ∀ᶠ i in l, δ i ≤ 1/2 ∧ ∀ j, density ((T.S i).missed (V j i) (δ i)) ≤ δ i := by
  let P := fun i (δ : ℝ) => δ ≤ 1/2 → ∀ j, density ((T.S i).missed (V j i) δ) ≤ δ
  have hp (δ : ℝ) (hd : 0 < δ) : ∀ᶠ i in l, P i δ := by
    by_cases he : δ ≤ 1/2
    · have ht : ∀ᶠ i in l, ∀ j, density ((T.S i).missed (V j i) δ) ≤ δ := by
        apply eventually_all.mpr
        intro j
        exact ((hv j).small hh hd (by linarith)).eventually_le_const hd
      exact ht.mono fun i hi _ => hi
    · exact Eventually.of_forall fun _ hn => (he hn).elim
  obtain ⟨δ,hd,ht,he⟩ := slow_eventually hl P hp
  refine ⟨δ,hd,ht,?_⟩
  filter_upwards [he,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i hi hi'
  exact ⟨hi'.le,hi hi'.le⟩

end Tower
end LinearTest.Expand
