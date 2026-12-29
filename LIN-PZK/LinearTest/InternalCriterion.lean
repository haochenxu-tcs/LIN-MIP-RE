import LinearTest.InternalExpectation

/-! # Matrix expectation criterion for the first equality of P L.2 -/
noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Filter Center
open scoped Matrix Topology InnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

private theorem project_unique {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (π : G →* (E ≃ₗᵢ[ℂ] E)) (x y : E)
    (hy : y ∈ RelativeT.fixed π ⊤) (hh : dist x y ≤ dist x (project π x)) :
    y = project π x := by
  let K := RelativeT.fixed π ⊤
  let z := project π x
  have hz : z ∈ K := project_fixed π _
  have hmid : (↑(1/2:ℝ) : ℂ) • (y+z) ∈ K := K.smul_mem _ (K.add_mem hy hz)
  have hk := project_nearest π x _ hmid
  rw [Complex.coe_smul] at hk
  rw [dist_eq_norm,dist_eq_norm,norm_sub_rev x y] at hh
  have he := pow_le_pow_left₀ (norm_nonneg _) hk 2
  change ‖x - z‖^2 ≤ ‖halfSum y z - x‖^2 at he
  rw [halfSum_sub,halfSum_sq,sub_sub_sub_cancel_right,norm_sub_rev z x] at he
  have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
  change ‖y - x‖^2 ≤ ‖x - z‖^2 at ht
  change y = z
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith only [he,ht,norm_nonneg (y-z)]))

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {U : Ultrafilter ℕ} {J : Type} {u : J → ∀ i, unitaryGroup (X i) ℂ}
    {C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)} {P : Equations J}

def expectationSeq (hc : ∀ i, starClosed (C i)) (A : Seq U X) : Seq U X :=
  ⟨fun i => matrixExpectation (C i) (A.val i),by
    obtain ⟨R,hr,ha⟩ := A.property
    exact ⟨R,hr,fun i => expectation_bound (C i) (hc i) (ha i)⟩⟩

theorem expectationSeq_mem (hc : ∀ i, starClosed (C i)) (A : Seq U X) (i : ℕ) :
    (expectationSeq hc A).val i ∈ C i := expectation_mem _ _

theorem expectationSeq_nearest (hc : ∀ i, starClosed (C i)) (A B : Seq U X)
    (hb : ∀ i, B.val i ∈ C i) :
    dist (A : Space U X) (expectationSeq hc A : Space U X) ≤
      dist (A : Space U X) (B : Space U X) :=
  le_of_tendsto_of_tendsto (tendsto_dist _ _) (tendsto_dist _ _)
    (Eventually.of_forall fun i => div_le_div_of_nonneg_right
      (expectation_nearest (C i) (hc i) (A.val i) (B.val i) (hb i)) (Real.sqrt_nonneg _))

theorem expectationSeq_iff (hc : ∀ i, starClosed (C i)) (A : Seq U X) :
    Represented (U : Filter ℕ) C A.val ↔ (A : Space U X) =
      (expectationSeq hc A : Space U X) := by
  constructor
  · rintro ⟨R,B,hb,ha,ht⟩
    let D : Seq U X := ⟨B,⟨max 0 R,le_max_left _ _,fun i Y =>
      (ha i Y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩
    have he := expectationSeq_nearest hc A D hb
    have hh : (A : Space U X) = (D : Space U X) := (coe_eq_iff A D).mpr ht
    exact dist_eq_zero.mp (le_antisymm (he.trans_eq (dist_eq_zero.mpr hh)) dist_nonneg)
  · intro he
    obtain ⟨R,_,ha⟩ := A.property
    exact ⟨R,(expectationSeq hc A).val,expectationSeq_mem hc A,
      fun i => expectation_bound _ (hc i) (ha i),(coe_eq_iff _ _).mp he⟩

theorem Solves.fixed_matrix (h : Solves (U : Filter ℕ) u P) (A : Seq U X) :
    (A : Space U X) ∈ RelativeT.fixed (action h.multiplicative) ⊤ ↔ ∀ j,
      Tendsto (fun i => ‖A.val i * (u j i).val - (u j i).val * A.val i‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) (U : Filter ℕ) (𝓝 0) := by
  have he (j : J) : conjMap U (realize u P (PresentedGroup.of j)) (A : Space U X) =
      conjMap U (u j) (A : Space U X) := h.conjugation _ _
  rw [fixed_iff h.multiplicative (PresentedGroup.closure_range_of (relators P))]
  apply forall_congr'
  intro j
  rw [← conjMap_fixed_iff,he,conjMap_fixed_iff]
  simp only [norm_sub_rev (A.val _ * _)]

theorem first_iff_projection (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hc : ∀ i, starClosed (C i)) :
    First (U : Filter ℕ) C u ↔ ∀ A : Seq U X,
      (expectationSeq hc A : Space U X) = project (action h.multiplicative) (A : Space U X) := by
  constructor
  · intro hf A
    have hi (B : Seq U X) :
        (B : Space U X) ∈ RelativeT.fixed (action h.multiplicative) ⊤ ↔
        Represented (U : Filter ℕ) C B.val := by
      obtain ⟨R,_,hb⟩ := B.property
      exact (h.fixed_matrix B).trans (hf R B.val hb).symm
    refine project_unique _ _ _ ((hi _).mpr ?_) ?_
    · obtain ⟨S,_,hs⟩ := (expectationSeq hc A).property
      exact ⟨S,_,expectationSeq_mem hc A,hs,(coe_eq_iff _ _).mp rfl⟩
    · obtain ⟨R,_,ha⟩ := A.property
      obtain ⟨B,_,he⟩ := project_bounded h.multiplicative hu A ha
      have hB : (B : Space U X) ∈ RelativeT.fixed (action h.multiplicative) ⊤ := by
        rw [he]
        exact project_fixed _ _
      have he' := (expectationSeq_iff hc B).mp ((hi B).mp hB)
      have hb := expectationSeq_nearest hc A _ (expectationSeq_mem hc B)
      rwa [← he',he] at hb
  · intro he R V hv
    let A : Seq U X := ⟨V,⟨max 0 R,le_max_left _ _,fun i Y =>
      (hv i Y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩
    refine (expectationSeq_iff hc A).trans (Iff.trans ?_ (h.fixed_matrix A))
    rw [he]
    exact ⟨fun hh => hh.symm ▸ project_fixed _ _,fun hh => (project_self _ hh).symm⟩

end LinearTest.Internal
