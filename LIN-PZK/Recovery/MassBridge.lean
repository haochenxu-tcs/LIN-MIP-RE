import Recovery.MassExtraction
import Recovery.MassWords

/-!
# From the corrected invariant chamber mass hypothesis to CutFloor

Only internal sets need to be tested. The measured hypothesis may be
on the *completed* counting ultraproduct. No Loeb representation of
the optimizing test, the walk operator, or the links is required.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Filter Finset ExpanderMass MeasureTheory ChamberMass
open scoped Classical Topology symmDiff ENNReal

variable {Z : ℕ → Type} [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)] {I : Type}
    (T : ∀ n, I → Equiv.Perm (Z n)) {q : ℕ}

def MeasuredFloor (q : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) [m : MeasurableSpace (∀ n, Z n)]
    (hm : m = MeasurableSpace.generateFrom (Set.range (internal U)))
    (hu : (U : Filter ℕ) ≤ atTop),
    MassFloor (countLimit U hm hu).completion (fun i => liftMap (fun n => T n i)) q

theorem internal_floor (hmass : MeasuredFloor T q)
    (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop) (s : ∀ n, Set (Z n))
    (hb : ∀ i, Tendsto (fun n => density (s n ∆ (T n i ⁻¹' s n))) (U : Filter ℕ) (𝓝 0)) :
    ∃ b : ℝ, Tendsto (fun n => density (s n)) (U : Filter ℕ) (𝓝 b) ∧
      (0 < b → 1/(q:ℝ) ≤ b) := by
  letI m : MeasurableSpace (∀ n, Z n) :=
    MeasurableSpace.generateFrom (Set.range (internal U))
  have hm : m = MeasurableSpace.generateFrom (Set.range (internal U)) := rfl
  let μ := countLimit U hm hu
  refine ⟨μ.real (internal U s),countLimit_tendsto U hm hu s,?_⟩
  intro hp
  have hme : MeasurableSet (internal U s) :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self _)
  have hin : Invariant μ.completion (fun i => liftMap (fun n => T n i)) (internal U s) := by
    intro i
    let R := liftMap (fun n => T n i)
    have he : μ (internal U s ∆ (R ⁻¹' internal U s)) = 0 := by
      have h₀ := tendsto_nhds_unique (tendsto_dlim U (fun n => s n ∆ (T n i ⁻¹' s n))) (hb i)
      unfold μ R
      rw [internal_preimage,← internal_symmDiff,countLimit_internal,h₀,ENNReal.ofReal_zero]
    apply ae_iff.mpr
    apply measure_mono_null _ (show μ.completion (internal U s ∆ (R ⁻¹' internal U s)) = 0 from he)
    intro x hx
    change ¬ (R x ∈ internal U s ↔ x ∈ internal U s) at hx
    simp only [Set.mem_symmDiff,Set.mem_diff,Set.mem_preimage]
    tauto
  have hp' : 0 < μ (internal U s) := by
    by_contra! h
    have he := nonpos_iff_eq_zero.mp h
    simp [measureReal_def,he] at hp
  exact hmass U hm hu _ hme.nullMeasurableSet hin hp'

variable {F V E : ℕ → Type} [∀ n, Fintype (F n)] {J : Type} [Fintype J]
    (G : ∀ n, Corners (F n) (V n) (E n))
    (s : ∀ n, (G n).ChamberSlots (Z n) J)

theorem cut_of_measured_words (hq : 0 < q) (hmass : MeasuredFloor T q)
    (hs : ∀ i, ∃ D, ∀ n, (s n).Word D (T n i)) : CutFloor G q := by
  by_contra hn
  obtain ⟨a,U,B,ha,hu,hb,hw⟩ := cut_witness G hn
  have ht : Tendsto (fun n => density ((s n).bad (B n))) (U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun _ => density_nonneg _) (fun n => (s n).bad_bound (B n)) ?_
    simpa only [mul_zero] using ((hb.const_mul 2).const_mul (Fintype.card J : ℝ))
  obtain ⟨b,hb',hf⟩ := internal_floor T hmass U hu (fun n => (s n).pull (B n))
    (fun i => by
      obtain ⟨D,hD⟩ := hs i
      refine squeeze_zero (fun _ => density_nonneg _) (fun n => (s n).word_bound (B n) (hD n)) ?_
      simpa only [add_zero,mul_zero] using ((ht.add ht).const_mul (D:ℝ)))
  have hh : Tendsto (fun n => (G n).Bmass (B n)) (U : Filter ℕ) (𝓝 b) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using hb'.sub ht)
      (by simpa only [add_zero] using hb'.add ht)
      (fun n => ((s n).compare (B n)).1) (fun n => ((s n).compare (B n)).2)
  have h₀ : 0 ≤ b := ge_of_tendsto hb' (Eventually.of_forall fun _ => density_nonneg _)
  have h₁ : a ≤ b * (1 - q*b) := ge_of_tendsto
    (hh.mul ((hh.const_mul (q:ℝ)).const_sub 1)) (hw.mono fun _ h => h.le)
  have h₂ := ha.trans_le h₁
  have h₃ : 0 < b := h₀.lt_of_ne (by rintro rfl; simp at h₂)
  have h₄ := (div_le_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))).mp (hf h₃)
  rw [mul_comm b] at h₄
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h₀ (sub_nonpos.mpr h₄)) h₂

theorem cut_of_measured (hq : 0 < q) (hmass : MeasuredFloor T q)
    (hs : ∀ n i, (s n).Shared (T n i)) : CutFloor G q :=
  cut_of_measured_words T G s hq hmass (fun i => ⟨1,fun n => (s n).single (hs n i)⟩)

variable {Y : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {Q : Type} [Fintype Q] [Nonempty Q] [Fintype I]

/-- P p. 16. Padding, panel permutations and the base projection may
all vary with n. The relative edit densities are separate, for each
generator. No exact action of the full structural group is required. -/
theorem cut_of_padded_words (e : ∀ n, Y n × Q ↪ Z n)
    (hpad : Tendsto (fun n => density (Set.range (e n))ᶜ) atTop (𝓝 0))
    (σ : ∀ n, I → Equiv.Perm (Y n))
    {h : ℝ} (hp : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (τ : ∀ n, I → Y n → Equiv.Perm Q)
    (hed : ∀ i, Tendsto (fun n => density
      {p : Y n × Q | T n i (e n p) ≠ e n (σ n i p.1, τ n i p.1 p.2)}) atTop (𝓝 0))
    (hs : ∀ i, ∃ D, ∀ n, (s n).Word D (T n i)) : CutFloor G (Fintype.card Q) := by
  refine cut_of_measured_words T G s Fintype.card_pos ?_ hs
  intro U m hm hu
  exact padded_floor U hm hu e (hpad.mono_left hu) σ T hp hexp τ
    (fun i => (hed i).mono_left hu)

end LinearTest.Pruning.Corners
