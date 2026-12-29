import LinearTest.InternalGap

/-! # Bounded representatives are closed at each fixed operator bound -/
noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Center Filter UniformSpace
open scoped Matrix Topology InnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {U : Ultrafilter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)]

def hasBound (U : Ultrafilter ℕ) (X : ℕ → Type) [∀ i, Fintype (X i)] (R : ℝ) :
    Set (Space U X) :=
  {x | ∃ A : Seq U X, (∀ i, OpBound (A.val i) R) ∧ (A : Space U X) = x}

theorem hasBound_convex (R : ℝ) : Convex ℝ (hasBound U X R) := by
  rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩ a b haa hbb he
  refine ⟨(a : ℂ) • A + (b : ℂ) • B,fun i Y => ?_,?_⟩
  · change ‖((a : ℂ) • A.val i + (b : ℂ) • B.val i) * Y‖ ≤ _
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg haa,
      Real.norm_of_nonneg hbb]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ha i Y) haa)
      (mul_le_mul_of_nonneg_left (hb i Y) hbb)).trans_eq ?_
    rw [← add_mul,he,one_mul]
  · rw [Completion.coe_add, Completion.coe_smul, Completion.coe_smul,
      Complex.coe_smul,Complex.coe_smul]

theorem tendsto_dist (A B : Seq U X) :
    Tendsto (fun i => ‖A.val i - B.val i‖ / Real.sqrt (Fintype.card (X i) : ℝ))
      (U : Filter ℕ) (𝓝 (dist (A : Space U X) (B : Space U X))) := by
  rw [dist_eq_norm,← Completion.coe_sub, Completion.norm_coe]
  exact tendsto_norm (A-B)

private theorem diagonal (P : ℕ → ℕ → Prop)
    (hu : (U : Filter ℕ) ≤ atTop)
    (hP : ∀ k, ∀ᶠ i in (U : Filter ℕ), P i k) :
    ∃ k : ℕ → ℕ, ∀ j, ∀ᶠ i in (U : Filter ℕ), P i (k i) ∧ j ≤ k i := by
  classical
  refine ⟨fun i => Nat.findGreatest (P i) i,fun j => ?_⟩
  filter_upwards [hP j, hu (eventually_ge_atTop j)] with i hi hji
  exact ⟨Nat.findGreatest_spec hji hi,Nat.le_findGreatest hji hi⟩

private theorem chooseSeq (A : ℕ → Seq U X) {R : ℝ} (ha : ∀ j i, OpBound ((A j).val i) R)
    (k : ℕ → ℕ) :
    ∃ B : Seq U X, (∀ i, OpBound (B.val i) R) ∧ ∀ i, B.val i = (A (k i)).val i := by
  let B : Seq U X := ⟨fun i => (A (k i)).val i,
    ⟨max 0 R,le_max_left _ _,fun i Y => (ha (k i) i Y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩
  exact ⟨B,fun i => ha (k i) i,fun i => rfl⟩

/-- A bounded choice of representatives passes to the limit by a diagonal
argument. The filter is free. Matrix dimensions need not increase. -/
theorem hasBound_closed (hu : (U : Filter ℕ) ≤ atTop) (R : ℝ) :
    IsClosed (hasBound U X R) := by
  classical
  apply isClosed_of_closure_subset
  intro x hx
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have hA (k : ℕ) : ∃ A : Seq U X, (∀ i, OpBound (A.val i) R) ∧
      dist x (A : Space U X) < r k := by
    obtain ⟨_,⟨A,ha,rfl⟩,ht⟩ := Metric.mem_closure_iff.mp hx (r k) (hr k)
    exact ⟨A,ha,ht⟩
  choose A ha ht using hA
  let P (i k : ℕ) := ∀ j ≤ k,
    ‖(A j).val i - (A k).val i‖ / Real.sqrt (Fintype.card (X i) : ℝ) < 2 * r j
  have hP (k : ℕ) : ∀ᶠ i in (U : Filter ℕ), P i k := by
    have hh : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ Finset.range (k+1),
        ‖(A j).val i - (A k).val i‖ / Real.sqrt (Fintype.card (X i) : ℝ) < 2 * r j := by
      refine (eventually_all_finset _).mpr fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hle : r k ≤ r j := one_div_le_one_div_of_le (by positivity)
        (add_le_add_right (Nat.cast_le.mpr hjk) _)
      refine (tendsto_dist (A j) (A k)).eventually_lt_const ?_
      rw [two_mul]
      refine (dist_triangle _ x _).trans_lt (add_lt_add ?_ ((ht k).trans_le hle))
      rw [dist_comm]
      exact ht j
    exact hh.mono fun i hi j hj => hi j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨k,hk⟩ := diagonal P hu hP
  obtain ⟨B,hb,hbe⟩ := chooseSeq A ha k
  refine ⟨B,hb,?_⟩
  have hdist (j : ℕ) : dist x (B : Space U X) ≤ 3 * r j := by
    have hle : dist (A j : Space U X) (B : Space U X) ≤ 2 * r j := by
      apply le_of_tendsto (tendsto_dist (A j) B)
      filter_upwards [hk j] with i hi
      rw [hbe i]
      exact (hi.1 j hi.2).le
    refine (dist_triangle _ (A j : Space U X) _).trans ?_
    refine (add_le_add (ht j).le hle).trans_eq ?_
    rw [show (3:ℝ) = 1+2 by norm_num,add_mul,one_mul]
  have hz : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := hz.const_mul 3
  rw [mul_zero] at hl
  exact (dist_eq_zero.mp (le_antisymm
    (ge_of_tendsto hl (Eventually.of_forall hdist)) dist_nonneg)).symm

end LinearTest.Internal
