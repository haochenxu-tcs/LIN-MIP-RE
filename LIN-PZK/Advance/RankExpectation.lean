import Advance.RankInterface

/-! The actual orthogonal projection on the fixed subspace of the
normalized trace Hilbert space, for every bounded sequence of matrices. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Filter Center
open scoped Topology
variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ}
  {v : J × Bool → ∀ i, unitaryGroup (X i) ℂ}
  {b L : ℕ → ℕ} {a : ℕ → ℝ} {T : ∀ i, Matrix (X i) (X i) ℂ}


omit [DecidableEq n] in
private theorem rank_op_scale {A : Matrix n n ℂ} {r : ℝ} (ha : OpBound A r) :
    OpBound (((1+|r| : ℝ)⁻¹ : ℂ) • A) 1 := by
  intro Y
  rw [Matrix.smul_mul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    one_mul,inv_mul_le_iff₀ (by positivity)]
  exact (ha Y).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self r).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _))

theorem WalkApprox.seq (h : WalkApprox U u v b) (A : Seq U X) :
    (powerSeq v b A : Space U X) = (powerSeq u b A : Space U X) := by
  obtain ⟨r,_,ha⟩ := A.property
  let t := 1+|r|
  have ht : 0 < t := by unfold t; positivity
  apply (coe_eq_iff _ _).mpr
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),fun ε hε => ?_⟩
  filter_upwards [h ((ε/2)/t) (by positivity)] with i hi
  have hs := hi _ (rank_op_scale (ha i))
  rw [delta,map_smul,map_smul,← smul_sub,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),mul_div_assoc] at hs
  change t⁻¹ * _ ≤ _ at hs
  rw [inv_mul_le_iff₀ ht,mul_div_cancel₀ _ ht.ne'] at hs
  exact hs.trans_lt (half_lt_self hε)

theorem rank_scalar_expectation [∀ i, Nonempty (X i)] {P₀ : Equations J}
    (h : Solves (U : Filter ℕ) u P₀)
    (hu : (U : Filter ℕ) ≤ atTop) (hT : RelativeT.Property (Presented P₀) ⊤) :
    ∃ (κ : ℝ) (b : ℕ → ℕ) (v : J × Bool → ∀ i, unitaryGroup (X i) ℂ),
      0 < κ ∧ κ ≤ 1 ∧ Tendsto b (U : Filter ℕ) atTop ∧
      (∀ i, RankPartition (fun j => v j i) κ) ∧ WalkEdits U u v ∧
      WalkApprox U u v b ∧ ScalarWalk U v b ∧ WalkIdempotent U v b ∧
      (∀ A : Seq U X, (powerSeq v b A : Space U X) =
        project (action h.multiplicative) (A : Space U X)) ∧
      ∀ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ), (∀ i, starClosed (C i)) →
        (First (U : Filter ℕ) C u ↔ Rounds U v b C) := by
  obtain ⟨M,hM,hR⟩ := h.slow_powers hu hT
  obtain ⟨_,L,_,hL,hp⟩ := h.power_bounds hu hT
  obtain ⟨κ,a,T,hk,ha,ht,hi⟩ := h.improvement hu hT
  have hmin : Tendsto (fun i => min (M i) (L i)) (U : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [hM.eventually (eventually_ge_atTop m),
      hL.eventually (eventually_ge_atTop m)] with i hm hl
    exact le_min hm hl
  obtain ⟨b,v,hb,hb',hpart,hed,happ⟩ := rank_tuples hu hmin hk ha ht hi
  have hbL : ∀ᶠ i in (U : Filter ℕ), b i ≤ L i :=
    Eventually.of_forall fun i => (hb' i).trans (min_le_right _ _)
  have hbM : ∀ᶠ i in (U : Filter ℕ), b i ≤ M i :=
    Eventually.of_forall fun i => (hb' i).trans (min_le_left _ _)
  obtain ⟨β,hβ,hlim,hpow⟩ := hp b hb hbL
  have hpos := lt_min hk zero_lt_one
  have hle : min κ 1 ≤ 1 := min_le_right _ _
  have lift (A : Seq U X) : (powerSeq v b A : Space U X) =
      project (action h.multiplicative) (A : Space U X) :=
    (happ.seq A).trans (hR b hb hbM A)
  refine ⟨min κ 1,b,v,hpos,hle,hb,hpart,hed,happ,rank_scalar_walk hpart hpos hle hb,
    happ.idempotent (rank_idempotent hβ hlim hpow),lift,?_⟩
  intro C hC
  rw [first_iff_projection h hu hC,rounds_iff hC]
  simp only [lift]

end LinearTest.Internal.Improvement
