import Advance.RankLimit

/-! Scalar diagonal estimates for channel powers in the original matrix coordinates. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Filter Center
open scoped Topology
variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ}
  {v : J × Bool → ∀ i, unitaryGroup (X i) ℂ}
  {b L : ℕ → ℕ} {a : ℕ → ℝ} {T : ∀ i, Matrix (X i) (X i) ℂ}


def ScalarBlocks (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (E : I → Matrix n n ℂ),
    (∀ i, Projection (E i)) ∧ (∀ i, E i ≠ 0) ∧
    (∀ i j, i ≠ j → E i * E j = 0) ∧ (∑ i, E i) = 1 ∧
    (∀ i j A, H (E i * A * E j) = E i * H A * E j) ∧
    ∀ i A, E i * A = A → A * E i = A →
      ‖H A - (A.trace / (E i).trace) • E i‖ ≤ σ * ‖A‖

def ScalarWalk (U : Ultrafilter ℕ) (w : J → ∀ i, unitaryGroup (X i) ℂ) (b : ℕ → ℕ) : Prop :=
  ∃ σ : ℕ → ℝ, (∀ i, 0 ≤ σ i) ∧ Tendsto σ (U : Filter ℕ) (𝓝 0) ∧
    ∀ i, ScalarBlocks (lazyMatrix (fun j => w j i) ^ b i) (σ i)

theorem RankPartition.diagonal {w : J → unitaryGroup n ℂ}
    (h : RankPartition w κ) (hk : 0 < κ) (hk' : κ ≤ 1) (m : ℕ) :
    ScalarBlocks (lazyMatrix w ^ m) (Real.sqrt ((1 - rankRate κ)^m)) := by
  obtain ⟨I,hI,E,hE,hn,ho,hs,hc,hg⟩ := h
  have ha := (rankRate_bounds hk hk').2
  refine ⟨I,hI,E,hE,hn,ho,hs,fun i j => rank_walk_bimod w m (fun l => hc l i)
    (fun l => hc l j),?_⟩
  intro i A hl hr
  have ht := rank_walk_mix ha (hE i) (fun j => hc j i) (hg i) hl hr m
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (pow_nonneg (sub_nonneg.mpr ha) m)]
  exact ht

theorem rank_scalar_walk (h : ∀ i, RankPartition (fun j => u j i) κ)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hb : Tendsto b (U : Filter ℕ) atTop) :
    ScalarWalk U u b := by
  obtain ⟨ha,ha'⟩ := rankRate_bounds hk hk'
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ha') (sub_lt_self _ ha)
  refine ⟨fun i => Real.sqrt ((1 - rankRate κ)^(b i)),fun _ => Real.sqrt_nonneg _,?_,
    fun i => (h i).diagonal hk hk' (b i)⟩
  simpa only [Real.sqrt_zero] using (ht.comp hb).sqrt

theorem rank_power_lip (w : J → unitaryGroup n ℂ) (m : ℕ) (A B : Matrix n n ℂ) :
    delta ((lazyMatrix w ^ m) A) ((lazyMatrix w ^ m) B) ≤ delta A B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    exact (div_le_div_of_nonneg_right (rank_walk_lip w _ _) (Real.sqrt_nonneg _)).trans ih

omit [DecidableEq n] in
theorem rank_delta_triangle (A B C : Matrix n n ℂ) :
    delta A C ≤ delta A B + delta B C := by
  rw [delta,delta,delta,← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub A B C) (Real.sqrt_nonneg _)

omit [DecidableEq n] in
theorem rank_delta_symm (A B : Matrix n n ℂ) : delta A B = delta B A := by
  rw [delta,delta,norm_sub_rev]

omit [Nonempty J] in
theorem WalkApprox.rounds (h : WalkApprox U u v b)
    (C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)) :
    Rounds U u b C ↔ Rounds U v b C := by
  constructor
  · intro hr ε hε
    filter_upwards [hr (ε/2) (by positivity),h (ε/2) (by positivity)] with i hi he
    intro A hA
    have h' := he A hA
    rw [rank_delta_symm] at h'
    exact (rank_delta_triangle _ _ _).trans
      ((add_le_add (hi A hA) h').trans_eq (add_halves ε))
  · intro hr ε hε
    filter_upwards [hr (ε/2) (by positivity),h (ε/2) (by positivity)] with i hi he
    intro A hA
    exact (rank_delta_triangle _ _ _).trans
      ((add_le_add (hi A hA) (he A hA)).trans_eq (add_halves ε))

end LinearTest.Internal.Improvement
