import Advance.RankDiagonal

/-! The diagonal walk implements the same conditional expectation.
The only missing approximation here is the reconstruction of finite
star subalgebras, not an additional change of spectral scale. -/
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

def WalkIdempotent (U : Ultrafilter ℕ) (w : J → ∀ i, unitaryGroup (X i) ℂ)
    (b : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ℕ), ∀ A : Matrix (X i) (X i) ℂ, OpBound A 1 →
    let H := lazyMatrix (fun j => w j i) ^ b i
    delta (H A) (H (H A)) ≤ ε

theorem WalkApprox.idempotent (h : WalkApprox U u v b)
    (hid : WalkIdempotent U u b) : WalkIdempotent U v b := by
  intro ε hε
  filter_upwards [h (ε/4) (by positivity),hid (ε/4) (by positivity)] with i he hi
  intro A hA
  let Q := lazyMatrix (fun j => v j i) ^ b i
  let M := lazyMatrix (fun j => u j i) ^ b i
  have h1 : delta (Q A) (M A) ≤ ε/4 := he A hA
  have h2 : delta (M A) (M (M A)) ≤ ε/4 := hi A hA
  have h3 : delta (M (M A)) (Q (M A)) ≤ ε/4 := by
    rw [rank_delta_symm]
    exact he _ (power_bound _ _ hA)
  have h4 : delta (Q (M A)) (Q (Q A)) ≤ ε/4 := by
    rw [rank_delta_symm]
    exact (rank_power_lip _ _ _ _).trans h1
  change delta (Q A) (Q (Q A)) ≤ _
  linarith only [h1,h2,h3,h4,rank_delta_triangle (Q A) (M A) (Q (Q A)),
    rank_delta_triangle (M A) (M (M A)) (Q (Q A)),
    rank_delta_triangle (M (M A)) (Q (M A)) (Q (Q A))]

theorem rank_idempotent {β : ℕ → ℝ}
    (hb : ∀ i, 0 < β i) (ht : Tendsto β (U : Filter ℕ) (𝓝 0))
    (h : ∀ i, PowerBounds (fun j => u j i) (b i) κ (β i)) :
    WalkIdempotent U u b := by
  intro ε hε
  have hlim : Tendsto (fun i => β i / Real.sqrt κ + β i) (U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_div,zero_add] using (ht.div_const (Real.sqrt κ)).add ht
  filter_upwards [hlim.eventually_le_const hε] with i hi
  intro A hA
  exact ((h i).idempotence (hb i).le hA).trans hi

/-- Data produced on the original sequence of matrix domains, before
selecting an approximating subalgebra. -/
def DiagonalLifts (U : Ultrafilter ℕ) (u : J → ∀ i, unitaryGroup (X i) ℂ) : Prop :=
  ∃ (κ : ℝ) (b : ℕ → ℕ) (v : J × Bool → ∀ i, unitaryGroup (X i) ℂ),
    0 < κ ∧ κ ≤ 1 ∧ Tendsto b (U : Filter ℕ) atTop ∧
    (∀ i, RankPartition (fun j => v j i) κ) ∧
    WalkEdits U u v ∧ WalkApprox U u v b ∧
    ScalarWalk U v b ∧ WalkIdempotent U v b ∧
    ∀ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ), (∀ i, starClosed (C i)) →
      (First (U : Filter ℕ) C u ↔ Rounds U v b C)

variable {P₀ : Equations J} [∀ i, Nonempty (X i)]

theorem rank_diagonal_lifts (h : Solves (U : Filter ℕ) u P₀)
    (hu : (U : Filter ℕ) ≤ atTop) (hT : RelativeT.Property (Presented P₀) ⊤)
    (hk : 0 < κ) (ha : ∀ i, 0 < a i) (ht : Tendsto a (U : Filter ℕ) (𝓝 0))
    (hi : ∀ i, Improved (fun j => u j i) κ (a i) (T i)) :
    DiagonalLifts U u := by
  obtain ⟨M,hM,hR⟩ := h.rounding_iff hu hT
  obtain ⟨k,L,_,hL,hp⟩ := h.power_bounds hu hT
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
  exact ⟨min κ 1,b,v,hpos,hle,hb,hpart,hed,happ,rank_scalar_walk hpart hpos hle hb,
    happ.idempotent (rank_idempotent hβ hlim hpow),
    fun C hC => (hR b hb hbM C hC).trans (happ.rounds C)⟩

theorem rank_solved (h : Solves (U : Filter ℕ) u P₀)
    (hu : (U : Filter ℕ) ≤ atTop) (hT : RelativeT.Property (Presented P₀) ⊤) :
    DiagonalLifts U u := by
  obtain ⟨κ,a,T,hk,ha,ht,hi⟩ := h.improvement hu hT
  exact rank_diagonal_lifts h hu hT hk ha ht hi

end LinearTest.Internal.Improvement
