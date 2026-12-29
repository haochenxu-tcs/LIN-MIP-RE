import Advance.ExpandAll

/-! # Uniform approximate-centralizer labels on all the retained components

Enumerating the finite sets of components changes the filter by comap.
This permits use of the graph smoothing theorem on every component,
with the *same* improvement threshold, error and constants on each level.
-/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset
open scoped Classical Topology BigOperators

variable {l : Filter ℕ}

theorem slow_eventually (hl : l ≤ atTop) (P : ℕ → ℝ → Prop)
    (hp : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, P i δ) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε l (𝓝 0) ∧ ∀ᶠ i in l, P i (ε i) := by
  let Q (i k : ℕ) := k = 0 ∨ P i (1 / ((k : ℝ)+1))
  let r (i : ℕ) := Nat.findGreatest (Q i) i
  have hr : Tendsto r l atTop := by
    apply tendsto_atTop.mpr
    intro k
    have ht : ∀ᶠ n in l, k ≤ n := hl (eventually_ge_atTop k)
    filter_upwards [ht,hp (1 / ((k:ℝ)+1)) (by positivity)] with i hi he
    exact Nat.le_findGreatest (P := Q i) hi (Or.inr he)
  refine ⟨fun i => 1 / ((r i:ℝ)+1),fun _ => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr,?_⟩
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  have hh : Q i (r i) := Nat.findGreatest_spec (P := Q i) (Nat.zero_le _) (Or.inl rfl)
  exact hh.resolve_left (ne_of_gt hi)

variable {Γ I Y : Type} [Fintype I] {a : I → Γ} {h : ℝ}

structure Frame [Fintype Y] (σ : I → Perm Y) (h C ρ ε : ℝ) where
  H : Type
  grp : Group H
  fin : Fintype H
  u : H → Perm Y
  unit : u 1 = 1
  mul : ∀ a b, d (u (a*b)) (u a * u b) ≤ 2*ε/h + (2*C+1)*ε
  comm : ∀ a, defect σ (u a) ≤ ε
  sep : ∀ a b, a ≠ b → 1 - 2*ε/h ≤ d (u a) (u b)
  round : ∀ x, defect σ x ≤ ρ → ∃ a, d (u a) x ≤ C*defect σ x + ε + 2*ε/h

attribute [instance] Frame.grp Frame.fin

variable [Group Γ] {X : ℕ → Type} [∀ i, Fintype (X i)] (T : Tower a h X l)

namespace Tower

abbrev Index := Σ i, (T.S i).Cell

theorem uniform_improvement (hh : 0 < h) {c b : ℝ}
    (hs : LocalSmooth a c b) (hb : 0 < b) (hc : 0 < c)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i in l, ∀ A, Improves ((T.S i).action A ∘ a) (2*c) (min (b/4) ((1/8)/(c+1))) δ := by
  cases isEmpty_or_nonempty T.Index with
  | inl he => exact Eventually.of_forall fun i A => (he.false ⟨i,A⟩).elim
  | inr hn =>
    obtain ⟨e,he⟩ := exists_surjective_nat T.Index
    let f (n : ℕ) := (e n).1
    let M := comap f l
    let σ := fun n => (T.S (f n)).action (e n).2
    have hm (g k : Γ) :
        Tendsto (fun n => d (σ n g * σ n k) (σ n (g*k))) M (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      have hf : Tendsto f M l := tendsto_comap
      filter_upwards [hf.eventually (T.mult g k η hη)] with n hn
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (invariant.nonneg _ _)]
      exact hn (e n).2
    have hexp : ∀ᶠ n in M, Expands (σ n ∘ a) h := Eventually.of_forall
      fun n => (T.S (f n)).expands (e n).2
    have ht := improvement_of_smoothing _ hh hexp hc.le
      (smooth_graphs a σ hs hb hc hm) δ hd
    filter_upwards [eventually_comap.mp ht] with i hi
    intro A
    obtain ⟨n,hn⟩ := he ⟨i,A⟩
    let P (z : T.Index) := Improves ((T.S z.1).action z.2 ∘ a)
      (2*c) (min (b/4) ((1/8)/(c+1))) δ
    have hz : P (e n) := hi n (congrArg Sigma.fst hn)
    rwa [hn] at hz

theorem labels [Countable Γ] (hT : RelativeT.Property Γ ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤) (hh : 0 < h) (hl : l ≤ atTop) :
    ∃ (C ρ : ℝ) (ε : ℕ → ℝ), 0 < C ∧ 0 < ρ ∧ (∀ i, 0 < ε i) ∧
      Tendsto ε l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ A, Nonempty (Frame ((T.S i).action A ∘ a) h C ρ (ε i)) := by
  obtain ⟨c,b,hc,hb,hs⟩ := Smooth.smoothing a hT ha
  let C := 2*c
  let ρ := min (b/4) ((1/8)/(c+1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨ε,he,ht,hu⟩ := slow_eventually hl (fun i δ =>
    ∀ A, Improves ((T.S i).action A ∘ a) C ρ δ) (T.uniform_improvement hh hs hb hc)
  have h₂ : Tendsto (fun i => 2*ε i) l (𝓝 0) := by simpa using ht.const_mul (2:ℝ)
  have hq : Tendsto (fun i => 2*ε i/h) l (𝓝 0) := by simpa using h₂.div_const h
  have hr : Tendsto (fun i => (2*C+1)*ε i) l (𝓝 0) := by simpa using ht.const_mul (2*C+1)
  have hs' : Tendsto (fun i => 2*(2*ε i/h)+2*((2*C+1)*ε i)) l (𝓝 0) := by
    simpa using (hq.const_mul 2).add (hr.const_mul 2)
  have ha' : Tendsto (fun i => 4*((2*C+1)*ε i)) l (𝓝 0) := by simpa using hr.const_mul 4
  refine ⟨C,ρ,ε,hC,hρ,he,ht,?_⟩
  filter_upwards [hu,h₂.eventually_lt_const hρ,hs'.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    ha'.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i hi hi' hs' ha'
  intro A
  obtain ⟨H,G,F,u,h1,hm,hd,hsep,hcapt⟩ := finite_labels hh ((T.S i).expands A) hC.le
    (he i).le hi'.le hs' ha' (hi A)
  exact ⟨⟨H,G,F,u,h1,hm,hd,hsep,hcapt⟩⟩

end Tower
end LinearTest.Expand
