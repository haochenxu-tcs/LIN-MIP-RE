import LinearTest.ExpanderMass

/-!
# Discarding the small components (P Theorem 4.2, p. 14)

Chambers outside the retained set have label `none`. All other chambers
have their component as label. The only graph fact needed is that two live
chambers in one panel belong to the same component. We prove the selection
step for arbitrary finite sets of labels, including the empty set. We then
prove almost-everywhere invariance on the measured limit of representatives
and use the corrected invariant-mass hypothesis to rule out a positive loss.
-/
noncomputable section
namespace LinearTest.SmallComponents

open Finset Filter MeasureTheory ExpanderMass ChamberMass
open scoped Classical Topology symmDiff

section Finite
variable {Z C : Type*} [Fintype Z] (c : Z → Option C)

def erased : Set Z := {z | c z = none}
def block (a : C) : Set Z := {z | c z = some a}
def chosen (s : Finset C) : Set Z := {z | ∃ a ∈ s, c z = some a}

omit [Fintype Z] in
theorem chosen_insert (a : C) (s : Finset C) :
    chosen c (insert a s) = block c a ∪ chosen c s := by
  ext z
  simp [chosen, block]

theorem chosen_additive (s : Finset C) :
    density (chosen c s) = ∑ a ∈ s, density (block c a) := by
  induction s using Finset.induction_on with
  | empty => simp [chosen, density, points]
  | @insert a s h ih =>
    have hd : Disjoint (block c a) (chosen c s) := by
      apply Set.disjoint_left.mpr
      rintro z hz ⟨b,hb,he⟩
      have eq := Option.some.inj ((show c z = some a from hz).symm.trans he)
      exact h (eq.symm ▸ hb)
    rw [chosen_insert, density_union hd, ih, sum_insert h]

/-- If the sum reaches a positive threshold, a subcollection attains it
with overshoot at most the weight of one component. -/
theorem select_union (s : Finset C) (w : C → ℝ) {a b : ℝ} (ha : 0 < a)
    (hw : ∀ i ∈ s, w i ≤ b) (hs : a ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, a ≤ ∑ i ∈ t, w i ∧ (∑ i ∈ t, w i) ≤ a + b := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty] at hs; exact ((not_le_of_gt ha) hs).elim
  | @insert i s his ih =>
    by_cases h : a ≤ ∑ j ∈ s, w j
    · obtain ⟨t,ht,hl,hu⟩ := ih (fun j hj => hw _ (mem_insert_of_mem hj)) h
      exact ⟨t, ht.trans (subset_insert _ _), hl, hu⟩
    · refine ⟨insert i s, Subset.rfl, hs, ?_⟩
      rw [sum_insert his]
      linarith only [hw i (mem_insert_self i s), not_le.mp h]

/-- A panel move cannot change the live component label except where
the source or destination was erased. -/
def Adjacent (T : Equiv.Perm Z) : Prop :=
  ∀ z, z ∉ erased c → T z ∉ erased c → c z = c (T z)

theorem density_preimage (T : Equiv.Perm Z) (s : Set Z) : density (T ⁻¹' s) = density s := by
  unfold density
  congr 2
  simp only [points, card_filter, Set.mem_preimage]
  exact Equiv.sum_comp T (fun x => if x ∈ s then 1 else (0 : ℕ))

theorem defect_bound (s : Finset C) (T : Equiv.Perm Z) (ht : Adjacent c T) :
    density (chosen c s ∆ (T ⁻¹' chosen c s)) ≤ density (erased c) + density (erased c) := by
  have hsub : points (chosen c s ∆ (T ⁻¹' chosen c s)) ⊆
      points (erased c) ∪ points (T ⁻¹' erased c) := by
    intro z hz
    by_cases h : z ∈ erased c
    · exact mem_union_left _ (mem_points.mpr h)
    by_cases h' : T z ∈ erased c
    · exact mem_union_right _ (mem_points.mpr h')
    have hiff : z ∈ chosen c s ↔ T z ∈ chosen c s := by
      simp only [chosen, Set.mem_setOf_eq, ht z h h']
    rcases Set.mem_symmDiff.mp (mem_points.mp hz) with hh | hh
    · exact (hh.2 (hiff.mp hh.1)).elim
    · exact (hh.2 (hiff.mpr hh.1)).elim
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  apply le_trans _ (congrArg (density (erased c) + ·) (density_preimage T (erased c))).le
  unfold density
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

variable [Fintype C]

def tiny (q : ℕ) := Finset.univ.filter fun a => density (block c a) < 1 / (2 * (q:ℝ))

def discarded (q : ℕ) := chosen c (tiny c q)

def retained (q : ℕ) := (erased c ∪ discarded c q)ᶜ

/-- Either take all the small components or stop at mass 1/(4q).
The upper bound here is 3/(4q). -/
theorem small_selection (q : ℕ) (hq : 0 < q) :
    ∃ t ⊆ tiny c q,
      min (density (discarded c q)) (1 / (q : ℝ) / 4) ≤ density (chosen c t) ∧
        density (chosen c t) ≤ 3 * (1 / (q : ℝ)) / 4 := by
  have hp : 0 < 1 / (q : ℝ) := by positivity
  have hw : ∀ i ∈ tiny c q, density (block c i) ≤ 1 / (q : ℝ) / 2 := by
    intro i hi
    rw [div_div, mul_comm (q:ℝ)]
    exact (mem_filter.mp hi).2.le
  by_cases h : 1 / (q : ℝ) / 4 ≤ density (discarded c q)
  · rw [discarded, chosen_additive] at h
    obtain ⟨t,ht,hlo,hhi⟩ := select_union _ _ (by positivity) hw h
    refine ⟨t,ht,?_⟩
    rw [chosen_additive]
    exact ⟨(min_le_right _ _).trans hlo, by linarith only [hhi]⟩
  · refine ⟨tiny c q,Subset.rfl,min_le_left _ _,?_⟩
    change density (discarded c q) ≤ _
    linarith only [hp, not_le.mp h]


theorem retained_density [Nonempty Z] (q : ℕ) :
    density (retained c q) = 1 - (density (erased c) + density (discarded c q)) := by
  have hd : Disjoint (erased c) (discarded c q) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨a,_,ha⟩
    exact Option.noConfusion ((show c z = none from hz).symm.trans ha)
  have ht := density_union (disjoint_compl_right (a := erased c ∪ discarded c q))
  rw [Set.union_compl_self, density_union hd] at ht
  have hu : density (Set.univ : Set Z) = 1 := by
    simp [density, points, div_self, Fintype.card_ne_zero]
  rw [hu] at ht
  unfold retained
  linarith

/-- If a symmetry permutes the surviving components and preserves the
erased set, discarding by mass preserves that symmetry. -/
theorem retained_invariant (q : ℕ) (g : Equiv.Perm Z) (a : Equiv.Perm C)
    (hg : ∀ z, c (g z) = (c z).map a) (z : Z) :
    g z ∈ retained c q ↔ z ∈ retained c q := by
  have hw (i : C) : density (block c (a i)) = density (block c i) := by
    have hset : g ⁻¹' block c (a i) = block c i := by
      ext x
      simp only [Set.mem_preimage, block, Set.mem_setOf_eq, hg]
      cases c x <;> simp
    rw [← density_preimage g (block c (a i)), hset]
  have ht (i : C) : a i ∈ tiny c q ↔ i ∈ tiny c q := by
    simp [tiny, hw]
  simp only [retained, erased, discarded, chosen, Set.mem_compl_iff, Set.mem_union,
    Set.mem_setOf_eq, hg]
  cases c z <;> simp [ht]

/-- A surviving component is retained in full exactly when its original
density reaches the prescribed threshold. -/
theorem retained_iff (q : ℕ) {z : Z} {i : C} (hz : c z = some i) :
    z ∈ retained c q ↔ 1 / (2 * (q:ℝ)) ≤ density (block c i) := by
  simp [retained, erased, discarded, chosen, hz, tiny]

/-- At most 2q labels can remain, even if the original number grows. -/
theorem retained_count [Nonempty Z] (q : ℕ) (hq : 0 < q) :
    (Finset.univ \ tiny c q).card ≤ 2*q := by
  let a := Finset.univ \ tiny c q
  have hlo : ∀ i ∈ a, 1 / (2 * (q:ℝ)) ≤ density (block c i) := by
    intro i hi
    simpa only [tiny, mem_filter, mem_univ, true_and, not_lt] using (mem_sdiff.mp hi).2
  have hh : (a.card : ℝ) * (1 / (2 * (q:ℝ))) ≤ 1 := by
    have hh := sum_le_sum hlo
    rw [sum_const, nsmul_eq_mul, ← chosen_additive] at hh
    exact hh.trans (density_le_one _)
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul] at hh
  exact_mod_cast hh

end Finite

section Limits

variable {Z C : ℕ → Type*} {I : Type*}
    [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    (T : ∀ n, I → Equiv.Perm (Z n)) (c : ∀ n, Z n → Option (C n))
    (hpanel : ∀ n i, Adjacent (c n) (T n i))
    (he : Tendsto (fun n => density (erased (c n))) atTop (𝓝 0))

/-- The corrected second hypothesis of P 4.2 on the counting limit.
Only internal sets will be queried in this argument. -/
def FloorInLimits (q : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop),
    letI m : MeasurableSpace (∀ n, Z n) :=
      MeasurableSpace.generateFrom (Set.range (internal U))
    MassFloor (countLimit (Z := Z) U rfl hu)
      (fun i => liftMap (fun n => T n i)) q

include hpanel he in
theorem invariant_union (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
    [m : MeasurableSpace (∀ n, Z n)] (hm : m = MeasurableSpace.generateFrom (Set.range (internal U)))
    (t : ∀ n, Finset (C n)) :
    Invariant (countLimit U hm hu) (fun i => liftMap (fun n => T n i))
      (internal U (fun n => chosen (c n) (t n))) := by
  intro i
  let s := fun n => chosen (c n) (t n)
  let D := fun n => s n ∆ (T n i ⁻¹' s n)
  have hz : Tendsto (fun n => density (D n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => density_nonneg _)
      (fun n => defect_bound (c n) (t n) (T n i) (hpanel n i))
    simpa only [add_zero] using he.add he
  haveI : IsProbabilityMeasure (countLimit U hm hu) := countLimit_prob U hm hu
  have h0 : countLimit U hm hu (internal U D) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (tendsto_nhds_unique (countLimit_tendsto U hm hu D) (hz.mono_left hu))
  unfold D at h0
  rw [internal_symmDiff, ← internal_preimage, measure_symmDiff_eq_zero_iff] at h0
  filter_upwards [h0] with x hx
  exact Iff.of_eq hx.symm

variable [∀ n, Fintype (C n)]

include hpanel he in
/-- The second use of the invariant-mass bound. In particular, there
is no assumption that limits of partial unions already lift to invariant
sets. The lift and its invariance are proved above. -/
theorem discarded_vanishes (q : ℕ) (hq : 0 < q) (hf : FloorInLimits T q) :
    Tendsto (fun n => density (discarded (c n) q)) atTop (𝓝 0) := by
  choose t _ hlo hhi using fun n => small_selection (c n) q hq
  let s := fun n => chosen (c n) (t n)
  have hp : 0 < 1 / (q : ℝ) := by positivity
  have ht : Tendsto (fun n => density (s n)) atTop (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro U hu
    letI m : MeasurableSpace (∀ n, Z n) :=
      MeasurableSpace.generateFrom (Set.range (internal U))
    let μ := countLimit (Z := Z) (m := m) U rfl hu
    have hi : MeasurableSet (internal U s) :=
      MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self _)
    have ht := countLimit_tendsto (m := m) U rfl hu s
    have h0 : μ.real (internal U s) = 0 := by
      have hs : μ.real (internal U s) ≤ 3 * (1 / (q:ℝ)) / 4 :=
        le_of_tendsto ht (Eventually.of_forall hhi)
      by_cases hz : μ (internal U s) = 0
      · exact (measureReal_def _ _).trans (by rw [hz]; rfl)
      have hfloor : 1 / (q : ℝ) ≤ μ.real (internal U s) :=
        hf U hu _ hi (invariant_union T c hpanel he U hu rfl t) (pos_iff_ne_zero.mpr hz)
      linarith
    rw [← h0]
    exact ht
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall (fun _ => ha.trans_le (density_nonneg _))
  · intro ε hε
    filter_upwards [ht.eventually_lt_const hε, ht.eventually_lt_const
      (show 0 < 1 / (q : ℝ) / 4 by positivity)] with n hn hsmall
    rcases le_total (density (discarded (c n) q)) (1 / (q : ℝ) / 4) with h | h
    · exact ((min_eq_left h).symm.le.trans (hlo n)).trans_lt hn
    · exact ((not_lt_of_ge ((min_eq_right h).symm.le.trans (hlo n))) hsmall).elim

include hpanel he in
theorem retained_dense (q : ℕ) (hq : 0 < q) (hf : FloorInLimits T q) :
    Tendsto (fun n => density (retained (c n) q)) atTop (𝓝 1) := by
  simp_rw [retained_density]
  simpa only [add_zero, sub_zero] using
    (he.add (discarded_vanishes T c hpanel he q hq hf)).const_sub 1

end Limits
section Expanded

variable {Y C : ℕ → Type*} {Q I : Type*}
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, Fintype (C n)]
    [Fintype Q] [Nonempty Q] [Fintype I]
    (σ : ∀ n, I → Equiv.Perm (Y n)) (T : ∀ n, I → Equiv.Perm (Y n × Q))
    (c : ∀ n, Y n × Q → Option (C n))

/-- Combine the actual finite expander estimates, their measured limit,
and the selection argument. Here the original ambient product is fixed
at each index, the panel moves can have vanishing projection errors, and
the set of component labels is allowed to vary. -/
theorem retained_of_expansion {h : ℝ} (hp : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (hed : ∀ i, Tendsto (fun n => density (errors (σ n i) (T n i))) atTop (𝓝 0))
    (hpanel : ∀ n i, Adjacent (c n) (T n i))
    (he : Tendsto (fun n => density (erased (c n))) atTop (𝓝 0)) :
    Tendsto (fun n => density (discarded (c n) (Fintype.card Q))) atTop (𝓝 0) ∧
    Tendsto (fun n => density (retained (c n) (Fintype.card Q))) atTop (𝓝 1) := by
  have hfloor : FloorInLimits T (Fintype.card Q) := by
    intro U hu
    letI m : MeasurableSpace (∀ n, Y n × Q) :=
      MeasurableSpace.generateFrom (Set.range (internal U))
    exact countLimit_floor (m := m) U rfl hu σ T hp hexp (fun i => (hed i).mono_left hu)
  exact ⟨discarded_vanishes T c hpanel he _ Fintype.card_pos hfloor,
    retained_dense T c hpanel he _ Fintype.card_pos hfloor⟩

end Expanded

section Padded

variable {Y Z C : ℕ → Type*} {Q I : Type*}
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)] [∀ n, Fintype (C n)]
    [Fintype Q] [Nonempty Q] [Fintype I]

/-- With padding as in P p. 16, the chamber set Z may be larger than
the product, by a vanishing fraction. The comparison with each panel
move on the original product need only hold outside a vanishing
fraction of the product. This version uses the completed measure. -/
theorem retained_of_padding (e : ∀ n, Y n × Q ↪ Z n)
    (hpad : Tendsto (fun n => density (Set.range (e n))ᶜ) atTop (𝓝 0))
    (σ : ∀ n, I → Equiv.Perm (Y n)) (T : ∀ n, I → Equiv.Perm (Z n))
    (τ : ∀ n, I → Y n → Equiv.Perm Q) (c : ∀ n, Z n → Option (C n))
    {h : ℝ} (hp : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (hed : ∀ i, Tendsto (fun n => density
      {p : Y n × Q | T n i (e n p) ≠ e n (σ n i p.1, τ n i p.1 p.2)}) atTop (𝓝 0))
    (hpanel : ∀ n i, Adjacent (c n) (T n i))
    (he : Tendsto (fun n => density (erased (c n))) atTop (𝓝 0)) :
    Tendsto (fun n => density (discarded (c n) (Fintype.card Q))) atTop (𝓝 0) ∧
    Tendsto (fun n => density (retained (c n) (Fintype.card Q))) atTop (𝓝 1) := by
  have hfloor : FloorInLimits T (Fintype.card Q) := by
    intro U hu
    letI m : MeasurableSpace (∀ n, Z n) :=
      MeasurableSpace.generateFrom (Set.range (internal U))
    have hf := padded_floor (m := m) U rfl hu e (hpad.mono_left hu)
      σ T hp hexp τ (fun i => (hed i).mono_left hu)
    exact fun s hs hi hpos => hf s hs.nullMeasurableSet hi hpos
  exact ⟨discarded_vanishes T c hpanel he _ Fintype.card_pos hfloor,
    retained_dense T c hpanel he _ Fintype.card_pos hfloor⟩

end Padded

end LinearTest.SmallComponents
