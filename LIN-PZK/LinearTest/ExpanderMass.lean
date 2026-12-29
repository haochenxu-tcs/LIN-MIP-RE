import LinearTest.ChamberMass
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mass floor from finite expanders in the application of P Theorem 4.2

The finite calculation uses the projection of a set, so no independence or
uniformity *within the set* is presumed. Uniform counting on the ambient
product is essential. We allow a different map in each generator slot and
charge every edit that changes the base point. No action law on words is
needed. Limiting statements use filters and allow the base sizes to vary.
-/
noncomputable section
namespace LinearTest.ExpanderMass
open Filter Finset MeasureTheory
open scoped Classical Topology symmDiff

variable {X Q I : Type*}

def points [Fintype X] (s : Set X) := Finset.univ.filter (· ∈ s)

@[simp] theorem mem_points [Fintype X] {s : Set X} {x : X} :
    x ∈ points s ↔ x ∈ s := by simp [points]

def density [Fintype X] (s : Set X) := ((points s).card : ℝ) / Fintype.card X

theorem density_nonneg [Fintype X] (s : Set X) : 0 ≤ density s := by
  unfold density
  positivity

theorem density_le_one [Fintype X] [Nonempty X] (s : Set X) : density s ≤ 1 := by
  rw [density, div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α := X))), one_mul]
  exact_mod_cast card_le_univ _

/-- Directed edge boundary, with index multiplicity. -/
def boundary (σ : X → X) (s : Set X) := s \ (σ ⁻¹' s)

/-- The usual edge expansion inequality, with the number of generators
absorbed in the constant. -/
def Expands [Fintype I] [Fintype X] (σ : I → Equiv.Perm X) (h : ℝ) : Prop :=
  ∀ s : Set X, h * min (density s) (1 - density s) ≤
    ∑ i, density (boundary (σ i) s)

/-- Cost of a label whose first coordinate need not match the base action.
Every exact skew product has zero such cost. -/
def errors (σ : X → X) (U : X × Q → X × Q) := {p | (U p).1 ≠ σ p.1}

variable [Fintype X] [Fintype Q]

theorem projection_size (s : Set (X × Q)) :
    (points (Prod.fst '' s)).card ≤ (points s).card ∧
    (points s).card ≤ (points (Prod.fst '' s)).card * Fintype.card Q := by
  have eq : points (Prod.fst '' s) = (points s).image Prod.fst := by
    ext x
    simp [Set.mem_image]
  constructor
  · rw [eq]
    exact card_image_le
  · rw [← card_univ, ← card_product]
    refine card_le_card ?_
    intro p hp
    exact mem_product.mpr ⟨mem_points.mpr ⟨p, mem_points.mp hp, rfl⟩, mem_univ _⟩

theorem projection_edge (s : Set (X × Q)) (σ : X → X) (U : X × Q → X × Q) :
    (points (boundary σ (Prod.fst '' s))).card ≤
      (points (s ∆ (U ⁻¹' s))).card + (points (errors σ U)).card := by
  refine le_trans ?_ (card_union_le _ _)
  refine le_trans ?_ (card_image_le (f := Prod.fst))
  refine card_le_card ?_
  intro x hx
  obtain ⟨⟨p, hp, rfl⟩, h⟩ := mem_points.mp hx
  refine mem_image.mpr ⟨p, ?_, rfl⟩
  by_cases e : (U p).1 = σ p.1
  · apply mem_union_left
    apply mem_points.mpr
    exact Or.inl ⟨hp, fun he => h ⟨U p,he,e⟩⟩
  · exact mem_union_right _ (mem_points.mpr e)

variable [Nonempty X] [Nonempty Q]

theorem projection_bounds (s : Set (X × Q)) :
    density s ≤ density (Prod.fst '' s) ∧
    density (Prod.fst '' s) ≤ Fintype.card Q * density s := by
  obtain ⟨lo,hi⟩ := projection_size s
  have q : (0 : ℝ) < Fintype.card Q := by exact_mod_cast (Fintype.card_pos (α := Q))
  have x : (0 : ℝ) < Fintype.card X := by exact_mod_cast (Fintype.card_pos (α := X))
  simp only [density, Fintype.card_prod, Nat.cast_mul]
  constructor
  · rw [div_le_div_iff₀ (by positivity) x, mul_comm (Fintype.card X : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) x.le
  · rw [← mul_div_assoc, div_le_div_iff₀ x (by positivity),
      mul_comm (Fintype.card X : ℝ), ← mul_assoc, mul_comm _ (Fintype.card Q : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast lo) q.le) x.le

theorem projection_edge_bound (s : Set (X × Q)) (σ : X → X) (U : X × Q → X × Q) :
    density (boundary σ (Prod.fst '' s)) ≤
      Fintype.card Q * (density (s ∆ (U ⁻¹' s)) + density (errors σ U)) := by
  simp only [density, Fintype.card_prod, Nat.cast_mul, ← add_div, ← mul_div_assoc]
  have q : (0 : ℝ) < Fintype.card Q := by exact_mod_cast (Fintype.card_pos (α := Q))
  have x : (0 : ℝ) < Fintype.card X := by exact_mod_cast (Fintype.card_pos (α := X))
  rw [div_le_div_iff₀ x (by positivity),
    mul_comm (Fintype.card X : ℝ), ← mul_assoc, mul_comm _ (Fintype.card Q : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast projection_edge s σ U) q.le) x.le

variable [Fintype I]

/-- Quantitative mass gap. If the defect vanishes, a positive density
must already be at least the reciprocal of the fiber cardinality. -/
theorem mass_gap (s : Set (X × Q)) (σ : I → Equiv.Perm X) (U : I → X × Q → X × Q)
    {h : ℝ} (hp : 0 < h) (hexp : Expands σ h) :
    h * (density s * (1 - Fintype.card Q * density s)) ≤
      Fintype.card Q * ∑ i, (density (s ∆ (U i ⁻¹' s)) + density (errors (σ i) (U i))) := by
  obtain ⟨lo,hi⟩ := projection_bounds s
  have a := density_nonneg s
  have b := density_le_one s
  refine le_trans ?_ ((hexp (Prod.fst '' s)).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ hp.le
    apply le_min
    · exact (mul_le_of_le_one_right a (sub_le_self _ (mul_nonneg (by positivity) a))).trans lo
    · apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hi 1) a)
      exact mul_le_of_le_one_left (sub_nonneg.mpr (density_le_one _)) b
  · rw [mul_sum]
    exact sum_le_sum fun i _ => projection_edge_bound s (σ i) (U i)

theorem positive_floor {q h a : ℝ} (hq : 0 < q) (hp : 0 < h)
    (ha : 0 < a) (hgap : h * (a * (1 - q * a)) ≤ 0) : 1 / q ≤ a := by
  by_contra! hh
  have hb := (lt_div_iff₀ hq).mp hh
  rw [mul_comm] at hb
  exact not_lt.mpr hgap (mul_pos hp (mul_pos ha (sub_pos.mpr hb)))

theorem exact_floor (s : Set (X × Q)) (σ : I → Equiv.Perm X)
    (τ : I → X → Equiv.Perm Q) {h : ℝ} (hp : 0 < h) (hexp : Expands σ h)
    (hi : ∀ i x z, (σ i x, τ i x z) ∈ s ↔ (x,z) ∈ s) (ha : 0 < density s) :
    1 / (Fintype.card Q : ℝ) ≤ density s := by
  let T : I → X × Q → X × Q := fun i p => (σ i p.1, τ i p.1 p.2)
  have he (i : I) : errors (σ i) (T i) = ∅ := by ext; simp [errors,T]
  have hs (i : I) : T i ⁻¹' s = s := by ext p; exact hi i p.1 p.2
  apply positive_floor (by exact_mod_cast (Fintype.card_pos (α := Q))) hp ha
  simpa [hs, he, density, points] using mass_gap s σ T hp hexp

section Limits

variable {J : Type*} {l : Filter J} [l.NeBot]
    {Y : J → Type*} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    (σ : ∀ j, I → Equiv.Perm (Y j))
    (U : ∀ j, I → Y j × Q → Y j × Q)
    {h : ℝ} (hp : 0 < h) (hexp : ∀ j, Expands (σ j) h)
    (hedit : ∀ i, Tendsto (fun j => density (errors (σ j i) (U j i))) l (𝓝 0))

include hp hexp hedit in
theorem limit_gap (s : ∀ j, Set (Y j × Q)) {a : ℝ} {b : I → ℝ}
    (ha : Tendsto (fun j => density (s j)) l (𝓝 a))
    (hb : ∀ i, Tendsto (fun j => density (s j ∆ (U j i ⁻¹' s j))) l (𝓝 (b i))) :
    h * (a * (1 - Fintype.card Q * a)) ≤ Fintype.card Q * ∑ i, b i := by
  have ht : ∀ i, Tendsto (fun j => density (s j ∆ (U j i ⁻¹' s j)) +
      density (errors (σ j i) (U j i))) l (𝓝 (b i)) := by
    intro i
    simpa only [add_zero] using (hb i).add (hedit i)
  exact le_of_tendsto_of_tendsto'
    ((ha.mul (tendsto_const_nhds.sub (ha.const_mul (Fintype.card Q : ℝ)))).const_mul h)
    ((tendsto_finset_sum univ (fun i _ => ht i)).const_mul (Fintype.card Q : ℝ))
    (fun j => mass_gap (s j) (σ j) (U j) hp (hexp j))

include hp hexp hedit in
theorem limit_floor (s : ∀ j, Set (Y j × Q)) {a : ℝ}
    (ha : Tendsto (fun j => density (s j)) l (𝓝 a))
    (hb : ∀ i, Tendsto (fun j => density (s j ∆ (U j i ⁻¹' s j))) l (𝓝 0))
    (hpos : 0 < a) : 1 / (Fintype.card Q : ℝ) ≤ a := by
  apply positive_floor (by exact_mod_cast (Fintype.card_pos (α := Q))) hp hpos
  simpa using limit_gap σ U hp hexp hedit s ha (b := fun _ => 0) hb

end Limits

section Dense

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Pass the quantitative gap from a dense algebra of sets to every
positive invariant measurable set, including non-internal ones. -/
theorem dense_floor (T : I → Ω → Ω) (ht : ∀ i, MeasurePreserving (T i) μ μ)
    {A : Set (Set Ω)} (hd : μ.MeasureDense A) {q : ℕ} (hq : 0 < q)
    {h : ℝ} (hp : 0 < h)
    (hgap : ∀ s ∈ A, h * (μ.real s * (1 - q * μ.real s)) ≤
      q * ∑ i, μ.real (s ∆ (T i ⁻¹' s))) :
    ChamberMass.MassFloor μ T q := by
  intro s hs hinv hpos
  have hr : 0 < μ.real s := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ s)
  apply positive_floor (by exact_mod_cast hq) hp hr
  let e := fun n : ℕ => 1 / ((n:ℝ)+1)
  choose t hmem herr using fun n : ℕ =>
    hd.approx s hs (measure_ne_top μ s) (e n) (by unfold e; positivity)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he' (n : ℕ) : μ.real (s ∆ t n) ≤ e n :=
    (ENNReal.toReal_lt_of_lt_ofReal (herr n)).le
  have ht' (n : ℕ) := hd.measurable _ (hmem n)
  have hc : Tendsto (fun n => μ.real (t n)) atTop (𝓝 (μ.real s)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ he
    intro n
    rw [dist_comm, Real.dist_eq]
    exact (abs_measureReal_sub_le_measureReal_symmDiff hs.nullMeasurableSet
      (ht' n).nullMeasurableSet).trans (he' n)
  have hb (n : ℕ) (i : I) : μ.real (t n ∆ (T i ⁻¹' t n)) ≤ e n + e n := by
    have hsi : T i ⁻¹' s =ᵐ[μ] s := by
      filter_upwards [hinv i] with x hx
      exact propext hx
    apply (measureReal_symmDiff_le (t := s) _).trans
    apply add_le_add
    · rw [symmDiff_comm]
      exact he' n
    · rw [← measureReal_congr (ae_eq_set_symmDiff hsi (EventuallyEq.rfl (f := T i ⁻¹' t n))),
        ← Set.preimage_symmDiff, (ht i).measureReal_preimage
        (hs.symmDiff (ht' n)).nullMeasurableSet]
      exact he' n
  have he2 : Tendsto (fun n => (q:ℝ) * ((Fintype.card I:ℝ) * (e n + e n))) atTop (𝓝 0) := by
    simpa using ((he.add he).const_mul (Fintype.card I:ℝ)).const_mul (q:ℝ)
  apply le_of_tendsto_of_tendsto'
    ((hc.mul (tendsto_const_nhds.sub (hc.const_mul (q:ℝ)))).const_mul h) he2
  intro n
  refine (hgap _ (hmem n)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => hb n i))

end Dense


section Internal
variable {Z : ℕ → Type*} (U : Ultrafilter ℕ)

/-- Representatives need not be quotiented: membership in an internal
set already factors through equality on an ultrafilter-large set. -/
def internal (s : ∀ n, Set (Z n)) : Set ((n : ℕ) → Z n) :=
  {x | ∀ᶠ n in (U : Filter ℕ), x n ∈ s n}

theorem internal_empty : internal (Z := Z) U (fun _ => ∅) = ∅ := by
  ext; simp [internal, NeBot.ne (f := (U : Filter ℕ))]

theorem internal_univ : internal (Z := Z) U (fun _ => Set.univ) = Set.univ := by
  ext; simp [internal]

theorem internal_compl (s : ∀ n, Set (Z n)) :
    internal U (fun n => (s n)ᶜ) = (internal U s)ᶜ := by
  ext; simp only [internal, Set.mem_setOf_eq, Set.mem_compl_iff]
  exact Ultrafilter.eventually_not

theorem internal_union (s t : ∀ n, Set (Z n)) :
    internal U (fun n => s n ∪ t n) = internal U s ∪ internal U t := by
  ext; simp [internal, Ultrafilter.eventually_or]

theorem internal_symmDiff (s t : ∀ n, Set (Z n)) :
    internal U (fun n => s n ∆ t n) = internal U s ∆ internal U t := by
  ext; simp only [internal,Set.mem_setOf_eq,Set.mem_symmDiff,Set.mem_diff,
    Ultrafilter.eventually_or, eventually_and, Ultrafilter.eventually_not]

theorem algebra : IsSetAlgebra (Set.range (internal (Z := Z) U)) := by
  constructor
  · exact ⟨_,internal_empty U⟩
  · rintro s ⟨t,rfl⟩
    exact ⟨_,internal_compl U t⟩
  · rintro s t ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_,internal_union U a b⟩

variable [∀ n, Nonempty (Z n)]

theorem internal_sub (s t : ∀ n, Set (Z n)) (h : internal U s ⊆ internal U t) :
    ∀ᶠ n in (U : Filter ℕ), s n ⊆ t n := by
  by_contra he
  have bad := Ultrafilter.eventually_not.mpr he
  let x := fun n => if e : ¬s n ⊆ t n then (Set.not_subset.mp e).choose else
    Classical.arbitrary (Z n)
  have hx : ∀ᶠ n in (U : Filter ℕ), x n ∈ s n ∧ x n ∉ t n := by
    filter_upwards [bad] with n hn
    dsimp [x]
    rw [dif_pos hn]
    exact (Set.not_subset.mp hn).choose_spec
  obtain ⟨hs,ht⟩ := eventually_and.mp hx
  exact (Ultrafilter.eventually_not.mp ht) (h (show x ∈ internal U s from hs))

theorem internal_eq (s t : ∀ n, Set (Z n)) (h : internal U s = internal U t) :
    ∀ᶠ n in (U : Filter ℕ), s n = t n := by
  filter_upwards [internal_sub U s t h.le, internal_sub U t s h.ge] with n hn hm
  exact Set.Subset.antisymm hn hm

theorem internal_disjoint (s t : ∀ n, Set (Z n)) (h : Disjoint (internal U s) (internal U t)) :
    ∀ᶠ n in (U : Filter ℕ), Disjoint (s n) (t n) := by
  have he : internal U s ⊆ internal U (fun n => (t n)ᶜ) := by
    rw [internal_compl]
    exact fun _ hx hy => Set.disjoint_left.mp h hx hy
  exact (internal_sub U s _ he).mono fun _ hn => Set.disjoint_left.mpr fun _ hx hy => hn hx hy

omit [∀ n, Nonempty (Z n)] in
/-- Countable saturation for decreasing sequences of internal sets over
any free ultrafilter on the naturals. -/
theorem empty_stage (hu : (U : Filter ℕ) ≤ atTop)
    (s : ℕ → Set ((n : ℕ) → Z n))
    (hi : ∀ k, s k ∈ Set.range (internal U)) (hd : Antitone s) (he : ⋂ k, s k = ∅) :
    ∃ k, s k = ∅ := by
  by_contra! hne
  choose t ht using hi
  let P (n k : ℕ) := ∃ z : Z n, ∀ i ≤ k, z ∈ t i n
  have hex (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), P n k := by
    obtain ⟨x,hx⟩ := hne k
    have hy : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ range (k+1), x n ∈ t i n := by
      refine (eventually_all_finset _).mpr ?_
      intro i hi'
      change x ∈ internal U (t i)
      rw [ht]
      exact hd (by simpa [Nat.lt_succ_iff] using hi') hx
    exact hy.mono fun n hn => ⟨x n, fun i hi' => hn i (mem_range.mpr (Nat.lt_succ_of_le hi'))⟩
  haveI : ∀ n, Nonempty (Z n) := fun n => ⟨(hne 0).choose n⟩
  let k : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  let x := fun n => if h : P n (k n) then h.choose else Classical.arbitrary (Z n)
  have hx : x ∈ ⋂ i, s i := by
    apply Set.mem_iInter.mpr
    intro i
    rw [← ht]
    change ∀ᶠ n in (U : Filter ℕ), x n ∈ t i n
    filter_upwards [hex i, hu (eventually_ge_atTop i)] with n hn hni
    have hk : P n (k n) := Nat.findGreatest_spec hni hn
    have hk' : i ≤ k n := Nat.le_findGreatest hni hn
    dsimp [x]
    rw [dif_pos hk]
    exact hk.choose_spec i hk'
  rw [he] at hx
  exact hx


variable [∀ n, Fintype (Z n)]
open scoped ENNReal

def dlim (s : ∀ n, Set (Z n)) : ℝ :=
  limUnder (U : Filter ℕ) fun n => density (s n)

theorem tendsto_dlim (s : ∀ n, Set (Z n)) :
    Tendsto (fun n => density (s n)) (U : Filter ℕ) (𝓝 (dlim U s)) := by
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).ultrafilter_le_nhds
    (U.map (fun n => density (s n))) (by
      rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
      exact Eventually.of_forall fun n => ⟨density_nonneg _,density_le_one _⟩)
  rw [Ultrafilter.coe_map] at ha
  have ht : Tendsto (fun n => density (s n)) (U : Filter ℕ) (𝓝 a) := ha
  rwa [dlim, ht.limUnder_eq]

theorem dlim_nonneg (s : ∀ n, Set (Z n)) : 0 ≤ dlim U s :=
  ge_of_tendsto (tendsto_dlim U s) (Eventually.of_forall fun _ => density_nonneg _)

def raw (s : Set (∀ n, Z n)) : ℝ≥0∞ :=
  if h : s ∈ Set.range (internal U) then ENNReal.ofReal (dlim U h.choose) else 0

theorem raw_internal (s : ∀ n, Set (Z n)) :
    raw U (internal U s) = ENNReal.ofReal (dlim U s) := by
  have hi : internal U s ∈ Set.range (internal U) := ⟨s,rfl⟩
  rw [raw, dif_pos hi]
  congr 1
  apply tendsto_nhds_unique _ (tendsto_dlim U s)
  apply (tendsto_dlim U hi.choose).congr'
  filter_upwards [internal_eq U _ _ hi.choose_spec] with n h
  exact congrArg density h

theorem raw_empty : raw (Z := Z) U ∅ = 0 := by
  rw [← internal_empty U, raw_internal]
  have h : dlim (Z := Z) U (fun _ => ∅) = 0 := by
    apply tendsto_nhds_unique (tendsto_dlim U _)
    simp [density,points]
  rw [h,ENNReal.ofReal_zero]

theorem raw_univ : raw (Z := Z) U Set.univ = 1 := by
  rw [← internal_univ U, raw_internal]
  have h : dlim (Z := Z) U (fun _ => Set.univ) = 1 := by
    apply tendsto_nhds_unique (tendsto_dlim U _)
    convert (tendsto_const_nhds (x := (1:ℝ)) (f := (U : Filter ℕ))) using 1
    funext n
    simp [density, points, div_self, Fintype.card_ne_zero]
  rw [h,ENNReal.ofReal_one]

theorem density_union {W : Type*} [Fintype W] {s t : Set W} (hd : Disjoint s t) :
    density (s ∪ t) = density s + density t := by
  have he : points (s ∪ t) = points s ∪ points t := by ext; simp
  have hp : Disjoint (points s) (points t) :=
    Finset.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd (mem_points.mp ha) (mem_points.mp hb)
  rw [density, he, card_union_of_disjoint hp, Nat.cast_add, add_div, density, density]

theorem raw_union {s t : Set (∀ n, Z n)} (hs : s ∈ Set.range (internal U))
    (ht : t ∈ Set.range (internal U)) (hd : Disjoint s t) :
    raw U (s ∪ t) = raw U s + raw U t := by
  obtain ⟨a,rfl⟩ := hs
  obtain ⟨b,rfl⟩ := ht
  rw [← internal_union, raw_internal, raw_internal, raw_internal,
    ← ENNReal.ofReal_add (dlim_nonneg U a) (dlim_nonneg U b)]
  congr 1
  apply tendsto_nhds_unique (tendsto_dlim U _)
  apply ((tendsto_dlim U a).add (tendsto_dlim U b)).congr'
  filter_upwards [internal_disjoint U a b hd] with n h
  exact (density_union h).symm

def content : AddContent (Set.range (internal (Z := Z) U)) :=
  (algebra U).isSetRing.addContent_of_union (raw U) (raw_empty U) (raw_union U)

theorem content_sigma (hu : (U : Filter ℕ) ≤ atTop) : (content (Z := Z) U).IsSigmaSubadditive := by
  apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum (algebra U).isSetRing
  intro f hf hUf hd
  refine addContent_iUnion_eq_sum_of_tendsto_zero (algebra U).isSetRing _ ?_ ?_ hf hUf hd
  · rintro _ ⟨s,rfl⟩
    change raw U _ ≠ ⊤
    rw [raw_internal]
    exact ENNReal.ofReal_ne_top
  · intro s hs ha he
    obtain ⟨k,hk⟩ := empty_stage U hu s hs ha he
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn' : s n = ∅ := Set.eq_empty_of_subset_empty ((ha hn).trans hk.le)
    rw [hn',addContent_empty]


variable [m : MeasurableSpace (∀ n, Z n)]
  (hm : m = MeasurableSpace.generateFrom (Set.range (internal U)))
  (hu : (U : Filter ℕ) ≤ atTop)

/-- The internal algebra with its counting ultralimits, extended to the
generated σ-algebra. The Loeb completion is taken below. -/
def countLimit : Measure (∀ n, Z n) :=
  (content U).measure (algebra U).isSetRing.isSetSemiring hm.le (content_sigma U hu)

theorem countLimit_internal (s : ∀ n, Set (Z n)) :
    countLimit U hm hu (internal U s) = ENNReal.ofReal (dlim U s) := by
  rw [countLimit, AddContent.measure_eq (content U) _ hm _ (Set.mem_range_self s)]
  exact raw_internal U s

theorem countLimit_prob : IsProbabilityMeasure (countLimit U hm hu) := by
  constructor
  rw [← internal_univ U, countLimit_internal, ← raw_internal, internal_univ]
  exact raw_univ U

theorem countLimit_tendsto (s : ∀ n, Set (Z n)) :
    Tendsto (fun n => density (s n)) (U : Filter ℕ)
      (𝓝 ((countLimit U hm hu).real (internal U s))) := by
  rw [measureReal_def, countLimit_internal, ENNReal.toReal_ofReal (dlim_nonneg U s)]
  exact tendsto_dlim U s

def liftMap (T : ∀ n, Z n → Z n) (x : ∀ n, Z n) : ∀ n, Z n := fun n => T n (x n)

omit [∀ n, Nonempty (Z n)] [∀ n, Fintype (Z n)] m in
theorem internal_preimage (T : ∀ n, Z n → Z n) (s : ∀ n, Set (Z n)) :
    liftMap T ⁻¹' (internal U s) = internal U (fun n => T n ⁻¹' s n) := rfl

theorem countLimit_preserving (T : ∀ n, Equiv.Perm (Z n)) :
    MeasurePreserving (liftMap (fun n => T n)) (countLimit U hm hu) (countLimit U hm hu) := by
  let f := liftMap (fun n => T n)
  let μ := countLimit U hm hu
  haveI : IsProbabilityMeasure μ := countLimit_prob U hm hu
  have hi : ∀ s : ∀ n, Set (Z n), MeasurableSet (internal U s) := by
    intro s
    rw [hm]
    exact MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self _)
  have hf : Measurable f := by
    have hgen : @Measurable _ _ m (MeasurableSpace.generateFrom
        (Set.range (internal (Z := Z) U))) f := by
      apply measurable_generateFrom
      rintro _ ⟨s,rfl⟩
      exact hi (fun n => T n ⁻¹' s n)
    rwa [← hm] at hgen
  refine ⟨hf,?_⟩
  change μ.map f = μ
  apply ext_of_generate_finite _ hm
    (fun _ ha _ hb _ => (algebra U).isSetRing.inter_mem ha hb)
  · rintro _ ⟨s,rfl⟩
    rw [Measure.map_apply hf (hi s)]
    change countLimit U hm hu (internal U (fun n => T n ⁻¹' s n)) =
      countLimit U hm hu (internal U s)
    rw [countLimit_internal, countLimit_internal]
    congr 1
    apply tendsto_nhds_unique _ (tendsto_dlim U s)
    apply (tendsto_dlim U _).congr'
    filter_upwards with n
    unfold density
    congr 2
    simp only [points, card_filter, Set.mem_preimage]
    exact Equiv.sum_comp (T n) (fun x => if x ∈ s n then 1 else (0:ℕ))
  · rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]


end Internal

omit [Fintype I] in
/-- Passing to the completed measure does not introduce new positive
invariant masses. Work with a measurable representative and use
preservation to pull back the exceptional sets. -/
theorem completion_floor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : I → Ω → Ω} (ht : ∀ i, MeasurePreserving (T i) μ μ) {q : ℕ}
    (hf : ChamberMass.MassFloor μ T q) : ChamberMass.MassFloor μ.completion T q := by
  intro u hs hi hpos
  let s : Set Ω := u
  have hn : NullMeasurableSet s μ := hs
  have eq := hn.toMeasurable_ae_eq
  have hj : ChamberMass.Invariant μ T (toMeasurable μ s) := by
    intro i
    have h₁ : ∀ᵐ x ∂μ, T i x ∈ s ↔ x ∈ s := hi i
    have h₂ : ∀ᵐ x ∂μ, toMeasurable μ s (T i x) = s (T i x) :=
      (ht i).quasiMeasurePreserving.ae eq
    filter_upwards [h₁,h₂,eq] with x h hx hy
    exact (iff_of_eq hx).trans (h.trans (iff_of_eq hy.symm))
  change 1 / (q:ℝ) ≤ μ.real s
  rw [← measureReal_congr eq]
  exact hf _ (measurableSet_toMeasurable _ _) hj (by rwa [measure_congr eq])

section Application

variable {Y : ℕ → Type*} [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    (U : Ultrafilter ℕ) [m : MeasurableSpace (∀ n, Y n × Q)]
    (hm : m = MeasurableSpace.generateFrom (Set.range (internal U)))
    (hu : (U : Filter ℕ) ≤ atTop)
    (σ : ∀ n, I → Equiv.Perm (Y n))
    (T : ∀ n, I → Equiv.Perm (Y n × Q))
    {h : ℝ} (hp : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (hedit : ∀ i, Tendsto (fun n => density (errors (σ n i) (T n i))) (U : Filter ℕ) (𝓝 0))

include hp hexp hedit in
/-- Counting ultralimit on representatives. The generator maps may have
arbitrary dependence on the auxiliary coordinate, subject to a vanishing
fraction of errors after projection to the base. -/
theorem countLimit_floor :
    ChamberMass.MassFloor (countLimit U hm hu) (fun i => liftMap (fun n => T n i))
      (Fintype.card Q) := by
  haveI := countLimit_prob U hm hu
  apply dense_floor _ (fun i => countLimit_preserving U hm hu (fun n => T n i))
    (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite _ (algebra U) hm)
    Fintype.card_pos hp
  rintro _ ⟨s,rfl⟩
  refine limit_gap σ (fun n i => T n i) hp hexp hedit s (countLimit_tendsto U hm hu s) ?_
  intro i
  have hi := countLimit_tendsto U hm hu (fun n => s n ∆ (T n i ⁻¹' s n))
  rw [internal_symmDiff] at hi
  exact hi

include hp hexp hedit in
/-- The invariant mass hypothesis of Theorem 4.2 for the completed
counting ultralimit of the product in the application on p. 16.
The expansion constant is uniform in n, the auxiliary set Q is fixed,
and first-coordinate errors vanish separately for each generator. -/
theorem loeb_floor :
    ChamberMass.MassFloor (countLimit U hm hu).completion
      (fun i => liftMap (fun n => T n i)) (Fintype.card Q) :=
  completion_floor (fun i => countLimit_preserving U hm hu (fun n => T n i))
    (countLimit_floor U hm hu σ T hp hexp hedit)

include hp hexp in
/-- A vanishing fraction of edits to an exact skew product is sufficient.
This covers left translation on the fixed finite quotient as a special case. -/
theorem edited_product_floor (τ : ∀ n, I → Y n → Equiv.Perm Q)
    (hed : ∀ i, Tendsto (fun n => density
      {p : Y n × Q | T n i p ≠ (σ n i p.1, τ n i p.1 p.2)}) (U : Filter ℕ) (𝓝 0)) :
    ChamberMass.MassFloor (countLimit U hm hu).completion
      (fun i => liftMap (fun n => T n i)) (Fintype.card Q) := by
  apply loeb_floor U hm hu σ T hp hexp
  intro i
  refine squeeze_zero (fun n => density_nonneg _) ?_ (hed i)
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p h
  apply mem_points.mpr
  intro he
  exact (mem_points.mp h) (congrArg Prod.fst he)

end Application


section Padding

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem density_compl (s : Set A) : density sᶜ = 1 - density s := by
  have h : density (s ∪ sᶜ) = density s + density sᶜ := density_union disjoint_compl_right
  have hu : density (Set.univ : Set A) = 1 := by
    simp [density, points, div_self, Fintype.card_ne_zero]
  rw [Set.union_compl_self, hu] at h
  linarith

theorem pull_upper (e : A ↪ B) (s : Set B) :
    density (e ⁻¹' s) ≤ density s + density (Set.range e)ᶜ := by
  have hn : (0:ℝ) < Fintype.card A := by exact_mod_cast (Fintype.card_pos (α := A))
  have hr : (points (Set.range e)).card = Fintype.card A := by
    have he : points (Set.range e) = univ.map e := by ext; simp [Set.mem_range]
    rw [he,card_map,card_univ]
  have he : density (e ⁻¹' s) * density (Set.range e) ≤ density s := by
    have hc : (points (e ⁻¹' s)).card ≤ (points s).card := by
      rw [← card_map (f := e)]
      refine card_le_card ?_
      intro b hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
      exact mem_points.mpr (show a ∈ e ⁻¹' s from mem_points.mp ha)
    unfold density
    rw [hr, ← mul_div_assoc, div_mul_cancel₀ _ hn.ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
  rw [density_compl]
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr (density_le_one (e ⁻¹' s)))
    (sub_nonneg.mpr (density_le_one (Set.range e)))]

theorem pull_lower (e : A ↪ B) (s : Set B) :
    density s - density (Set.range e)ᶜ ≤ density (e ⁻¹' s) := by
  have h := pull_upper e sᶜ
  rw [Set.preimage_compl, density_compl, density_compl s] at h
  linarith

omit [Nonempty A] in
theorem density_union_bound {s t w : Set A} (h : s ⊆ t ∪ w) :
    density s ≤ density t + density w := by
  unfold density
  rw [← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr ((card_le_card (show points s ⊆ points t ∪ points w by
    simpa only [Finset.subset_iff, mem_points, mem_union] using (fun x hx => @h x hx)
    )).trans (card_union_le _ _))

omit [Nonempty A] [Nonempty B] [Fintype B] in
theorem defect_pull (e : A ↪ B) (s : Set B) (D : A → A) (T : B → B) :
    density ((e ⁻¹' s) ∆ (D ⁻¹' (e ⁻¹' s))) ≤
      density (e ⁻¹' (s ∆ (T ⁻¹' s))) + density {p : A | T (e p) ≠ e (D p)} := by
  apply density_union_bound
  intro x hx
  by_cases h : T (e x) = e (D x)
  · left
    simp only [Set.mem_preimage, Set.mem_symmDiff, Set.mem_diff, h] at hx ⊢
    exact hx
  · exact Or.inr h

variable {Y Z : ℕ → Type*} [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    (U : Ultrafilter ℕ) [m : MeasurableSpace (∀ n, Z n)]
    (hm : m = MeasurableSpace.generateFrom (Set.range (internal U)))
    (hu : (U : Filter ℕ) ≤ atTop)
    (e : ∀ n, Y n × Q ↪ Z n)
    (hpad : Tendsto (fun n => density (Set.range (e n))ᶜ) (U : Filter ℕ) (𝓝 0))

include hpad in
theorem tendsto_pull (s : ∀ n, Set (Z n)) :
    Tendsto (fun n => density (e n ⁻¹' s n)) (U : Filter ℕ)
      (𝓝 ((countLimit U hm hu).real (internal U s))) := by
  have ht := countLimit_tendsto U hm hu s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using ht.sub hpad)
    (by simpa only [add_zero] using ht.add hpad) (fun n => pull_lower _ _) (fun n => pull_upper _ _)

variable (σ : ∀ n, I → Equiv.Perm (Y n)) (T : ∀ n, I → Equiv.Perm (Z n))
    {h : ℝ} (hp : 0 < h) (hexp : ∀ n, Expands (σ n) h)

include hp hexp hpad in
/-- Vanishing padding of the chamber copies is allowed. Z n may be any
larger finite set. Only the action on the embedded product is compared. -/
theorem padded_floor (τ : ∀ n, I → Y n → Equiv.Perm Q)
    (hed : ∀ i, Tendsto (fun n => density
      {p : Y n × Q | T n i (e n p) ≠ e n (σ n i p.1, τ n i p.1 p.2)}) (U : Filter ℕ) (𝓝 0)) :
    ChamberMass.MassFloor (countLimit U hm hu).completion
      (fun i => liftMap (fun n => T n i)) (Fintype.card Q) := by
  haveI := countLimit_prob U hm hu
  have ht := fun i => countLimit_preserving U hm hu (fun n => T n i)
  apply completion_floor ht
  apply dense_floor _ ht (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite _ (algebra U) hm)
    Fintype.card_pos hp
  rintro _ ⟨s,rfl⟩
  let D := fun n i (p : Y n × Q) => (σ n i p.1, τ n i p.1 p.2)
  let b := fun i n => density (e n ⁻¹' (s n ∆ (T n i ⁻¹' s n))) +
    density {p : Y n × Q | T n i (e n p) ≠ e n (D n i p)}
  let μ := countLimit U hm hu
  have hb (i : I) : Tendsto (b i) (U : Filter ℕ) (𝓝 (μ.real (internal U s ∆
       (liftMap (fun n => T n i) ⁻¹' internal U s)))) := by
    have hc := (tendsto_pull U hm hu e hpad (fun n => s n ∆ (T n i ⁻¹' s n))).add (hed i)
    rw [internal_symmDiff,add_zero] at hc
    exact hc
  have ha := tendsto_pull U hm hu e hpad s
  apply le_of_tendsto_of_tendsto'
    ((ha.mul (tendsto_const_nhds.sub (ha.const_mul (Fintype.card Q : ℝ)))).const_mul h)
    ((tendsto_finset_sum univ (fun i _ => hb i)).const_mul (Fintype.card Q : ℝ))
  intro n
  apply (mass_gap (e n ⁻¹' s n) (σ n) (D n) hp (hexp n)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  have he : density (errors (σ n i) (D n i)) = 0 := by simp [density,points,errors,D]
  rw [he,add_zero]
  exact defect_pull (e n) (s n) (D n i) (T n i)

end Padding

end LinearTest.ExpanderMass
