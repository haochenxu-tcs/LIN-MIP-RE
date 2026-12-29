import Advance.PathLabels

/-! # A single vanishing error for all label actions of the same stage -/
noncomputable section
namespace LinearTest.Path
open Filter Equiv Hamming Finset ChartsRecovery Expand
open scoped Classical Topology

variable {I : Type} [Fintype I] {Y : Type} [Fintype Y]

structure Bound (σ : I → Perm Y) (L : Slot Y) (η : ℝ) : Prop where
  unit : L.u 1 = 1
  mul : ∀ x y, d (L.u (x*y)) (L.u x * L.u y) ≤ η
  comm : ∀ x, defect σ (L.u x) ≤ η
  sep : ∀ x y, x ≠ y → 1-η ≤ d (L.u x) (L.u y)

theorem nil_bound (σ : I → Perm Y) {η : ℝ} (h : 0 ≤ η) : Bound σ (Slot.nil _) η := by
  refine ⟨rfl,fun x y => ?_,fun x => ?_,fun x y hxy => False.elim (hxy (Subsingleton.elim (α:=Unit) x y))⟩
  · change d (1 : Perm Y) (1 * 1) ≤ η
    rw [one_mul,invariant.self]
    exact h
  · change defect σ 1 ≤ η
    rw [defect_one]
    exact h

theorem Tuned.bound {σ : I → Perm Y} {L : Slot Y} {h C ρ ε : ℝ}
    (ht : Tuned σ L h C ρ ε) :
    Bound σ L (|2*ε/h + (2*C+1)*ε| + |ε| + |2*ε/h|) := by
  refine ⟨ht.unit,fun x y => ?_,fun x => ?_,fun x y hxy => ?_⟩
  · exact (ht.mul x y).trans (((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _))).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · exact (ht.comm x).trans (((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · exact (sub_le_sub_left ((le_abs_self _).trans (le_add_of_nonneg_left
      (by positivity))) _).trans (ht.sep x y hxy)

variable {Γ : Type} [Group Γ] {a : I → Γ} {h : ℝ} {l : Filter ℕ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {T : Tower a h X l}

structure Regulated (G : Atlas T) (η : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ η i
  tends : Tendsto η l (𝓝 0)
  bound : ∀ i (A : (T.S i).Cell), Bound ((T.S i).action A ∘ a) (G.L i A) (η i)

theorem regulated [Countable Γ] (T : Tower a h X l)
    (hT : RelativeT.Property Γ ⊤) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hh : 0 < h) (hl : l ≤ atTop) : ∃ (G : Atlas T) (η : ℕ → ℝ), Regulated G η := by
  obtain ⟨C,ρ,ε,_,hρ,_,he,ht⟩ := T.labels hT ha hh hl
  let P := fun i (A : (T.S i).Cell) => ∃ L, Tuned ((T.S i).action A ∘ a) L h C ρ (ε i)
  let L := fun i (A : (T.S i).Cell) => if H : P i A then H.choose else Slot.nil _
  let η := fun i => |2*ε i/h + (2*C+1)*ε i| + |ε i| + |2*ε i/h|
  have hη : Tendsto η l (𝓝 0) := by
    have hq : Tendsto (fun i => 2*ε i/h) l (𝓝 0) := by simpa using (he.const_mul 2).div_const h
    have hr : Tendsto (fun i => 2*ε i/h + (2*C+1)*ε i) l (𝓝 0) := by
      simpa using hq.add (he.const_mul (2*C+1))
    simpa only [abs_zero,add_zero] using (hr.abs.add he.abs).add hq.abs
  have hs (f : ℕ → ℕ) (hf : Tendsto f atTop l) (A : ∀ n, (T.S (f n)).Cell) :
      Sound (fun n => (T.S (f n)).action (A n) ∘ a) (fun n => L (f n) (A n)) := by
    refine sound_of_tuned (h:=h) (C:=C) hρ (he.comp hf) ?_
    filter_upwards [hf.eventually ht] with i hi
    have H : P (f i) (A i) := tuned_of_frame (hi (A i)).some
    rw [show L (f i) (A i) = H.choose by unfold L; rw [dif_pos H]]
    exact H.choose_spec
  refine ⟨⟨L,hs⟩,η,fun i => by unfold η;positivity,hη,fun i A => ?_⟩
  change Bound _ (L i A) (η i)
  by_cases H : P i A
  · rw [show L i A = H.choose by unfold L; rw [dif_pos H]]
    exact H.choose_spec.bound
  · rw [show L i A = Slot.nil _ by unfold L; rw [dif_neg H]]
    exact nil_bound _ (by unfold η; positivity)

end LinearTest.Path
