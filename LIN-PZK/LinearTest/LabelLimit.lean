import LinearTest.FiniteLabels

/-!
# Finite labels along a filter of expanding components (P J.3)

Finite minimization chooses the best common target ε for each coordinate.
This allows a common small-defect threshold ρ and every fixed eventual
improvement target, including along a non-countably-generated filter.
A single group sequence captures all vanishing-defect sequences.
-/
noncomputable section
namespace LinearTest.Hamming
open Equiv ExpanderMass Filter Finset
open scoped Topology

private theorem least_target {I X : Type} [Fintype I] [Fintype X]
    (σ : I → Perm X) (C : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 ≤ ε ∧ Improves σ C ρ ε ∧ ∀ δ, Improves σ C ρ δ → ε ≤ δ := by
  classical
  let B := {b : Perm X // defect σ b ≤ ρ}
  letI : Nonempty B := ⟨⟨1,by rw [defect_one]; exact hρ.le⟩⟩
  let D (b : B) (c : Perm X) := max (defect σ c) (d b.val c - C * defect σ b.val)
  choose u _ hu using fun b => exists_min_image univ (D b) univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun b => D b (u b)) univ_nonempty
  refine ⟨D b (u b),(defect_nonneg _ _).trans (le_max_left ..),?_,?_⟩
  · intro a ha
    let x : B := ⟨a,ha⟩
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hb x (mem_univ _))
    exact ⟨u x,h₁,(sub_le_iff_le_add'.mp h₂)⟩
  · intro δ hd
    obtain ⟨c,hc,hc'⟩ := hd b.val b.property
    exact (hu b c (mem_univ _)).trans (max_le hc (sub_le_iff_le_add'.mpr hc'))

variable {I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)]
    {l : Filter ℕ} (σ : ∀ i, I → Perm (X i)) {C ρ h : ℝ}

/-- One target sequence suffices for all the improvements, including
the permutations that will be chosen after the labels have been fixed. -/
theorem improvement_targets (hρ : 0 < ρ)
    (hi : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, Improves (σ i) C ρ δ) :
    ∃ ε : ℕ → ℝ, Tendsto ε l (𝓝 0) ∧ (∀ i, 0 ≤ ε i) ∧ ∀ i, Improves (σ i) C ρ (ε i) := by
  choose ε he hi' hm using fun i => least_target (σ i) C hρ
  refine ⟨ε,Metric.tendsto_nhds.mpr ?_,he,hi'⟩
  intro δ hd
  filter_upwards [hi _ (half_pos hd)] with i hk
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (he i)]
  exact (hm i _ hk).trans_lt (half_lt_self hd)

theorem label_limit (hh : 0 < h) (hexp : ∀ᶠ i in l, Expands (σ i) h)
    (hc : 0 ≤ C) (hρ : 0 < ρ)
    (hi : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, Improves (σ i) C ρ δ) :
    ∃ (H : ℕ → Type) (_ : ∀ i, Group (H i)) (_ : ∀ i, Fintype (H i))
      (u : ∀ i, H i → Perm (X i)) (ε : ℕ → ℝ),
      Tendsto ε l (𝓝 0) ∧ (∀ i, u i 1 = 1) ∧
      (∀ i a b, d (u i (a*b)) (u i a * u i b) ≤ 2*ε i/h + (2*C+1)*ε i) ∧
      (∀ i a, defect (σ i) (u i a) ≤ ε i) ∧
      (∀ i a b, a ≠ b → 1 - 2*ε i/h ≤ d (u i a) (u i b)) ∧
      ∀ b : ∀ i, Perm (X i), Tendsto (fun i => defect (σ i) (b i)) l (𝓝 0) →
        ∃ a : ∀ i, H i, Tendsto (fun i => d (u i (a i)) (b i)) l (𝓝 0) := by
  classical
  obtain ⟨ε,ht,he,him⟩ := improvement_targets σ hρ hi
  let q (i : ℕ) := 2 * ε i / h
  let r (i : ℕ) := (2*C+1)*ε i
  have ht₂ : Tendsto (fun i => 2 * ε i) l (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 2
  have hq : Tendsto q l (𝓝 0) := by simpa only [zero_div] using ht₂.div_const h
  have hr : Tendsto r l (𝓝 0) := by simpa only [mul_zero] using ht.const_mul (2*C+1)
  let good (i : ℕ) := Expands (σ i) h ∧ 2*ε i ≤ ρ ∧
    2*q i + 2*r i < 1/2 ∧ 4*r i < 1/2
  have hg : ∀ᶠ i in l, good i := by
    have h₁ : Tendsto (fun i => 2*q i + 2*r i) l (𝓝 0) := by
      simpa only [mul_zero,zero_add] using (hq.const_mul 2).add (hr.const_mul 2)
    have h₂ : Tendsto (fun i => 4*r i) l (𝓝 0) := by simpa only [mul_zero] using hr.const_mul 4
    have hp : (0 : ℝ) < 1/2 := by norm_num
    filter_upwards [hexp, ht₂.eventually_lt_const hρ, h₁.eventually_lt_const hp,
      h₂.eventually_lt_const hp] with i ha hb hk hd
    exact ⟨ha,hb.le,hk,hd⟩
  have choose_labels (i : ℕ) :
      ∃ (H : Type) (_ : Group H) (_ : Fintype H) (u : H → Perm (X i)),
        u 1 = 1 ∧ (∀ a b, d (u (a*b)) (u a * u b) ≤ q i + r i) ∧
        (∀ a, defect (σ i) (u a) ≤ ε i) ∧
        (∀ a b, a ≠ b → 1 - q i ≤ d (u a) (u b)) ∧
        (good i → ∀ x, defect (σ i) x ≤ ρ →
          ∃ a, d (u a) x ≤ C*defect (σ i) x + ε i + q i) := by
    by_cases hi : good i
    · obtain ⟨H,G,F,u,hu,hm,hd,hs,hcap⟩ := finite_labels hh hi.1 hc (he i) hi.2.1
        hi.2.2.1 hi.2.2.2 (him i)
      exact ⟨H,G,F,u,hu,hm,hd,hs,fun _ => hcap⟩
    · refine ⟨Unit,inferInstance,inferInstance,fun _ => 1,rfl,?_,?_,?_,fun h => (hi h).elim⟩
      · intro a b
        change d (1 : Perm (X i)) (1*1) ≤ _
        rw [one_mul,invariant.self]
        have he' := he i
        unfold q r
        positivity
      · intro a
        rw [defect_one]
        exact he i
      · intro a b h
        exact (h (Subsingleton.elim _ _)).elim
  choose H G F u hu hm hd hs hcap using choose_labels
  refine ⟨H,G,F,u,ε,ht,hu,hm,hd,hs,?_⟩
  intro b hb
  letI : ∀ i, Group (H i) := G
  choose! a ha using fun i hi hρ => hcap i hi (b i) hρ
  have hlim := ((hb.const_mul C).add ht).add hq
  rw [mul_zero,zero_add,zero_add] at hlim
  refine ⟨a,squeeze_zero' (Eventually.of_forall (fun i => invariant.nonneg _ _)) ?_ hlim⟩
  filter_upwards [hg,hb.eventually_lt_const hρ] with i hgi hbi
  exact ha i hgi hbi.le

end LinearTest.Hamming
