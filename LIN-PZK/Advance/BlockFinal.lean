import Advance.BlockLine

/-! # High spectral lines for the corrected walk from the presentation -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}

variable {Q A W : Matrix n n ℂ} {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
  {σ μ ρ : ℝ}
attribute [local instance] Matrix.frobeniusNormedSpace

theorem HighLine.flip (hf : Channel F) (hp : Projection P) (hq : Projection Q)
    (h : HighLine F ρ P Q) : HighLine F ρ Q P := by
  intro μ ν V W hV hV' hv he hm hW hW' hw he' hm'
  have h1 : P*Vᴴ=Vᴴ := by
    simpa only [conjTranspose_mul,hp.herm] using congrArg conjTranspose hV'
  have h2 : Vᴴ*Q=Vᴴ := by
    simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hV
  have h3 : P*Wᴴ=Wᴴ := by
    simpa only [conjTranspose_mul,hp.herm] using congrArg conjTranspose hW'
  have h4 : Wᴴ*Q=Wᴴ := by
    simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hW
  obtain ⟨c,hc⟩ := h μ ν Vᴴ Wᴴ h1 h2
    (fun hz => hv (by simpa using congrArg conjTranspose hz))
    (by rw [hf.map_star,he,conjTranspose_smul,star_trivial]) hm h3 h4
    (fun hz => hw (by simpa using congrArg conjTranspose hz))
    (by rw [hf.map_star,he',conjTranspose_smul,star_trivial]) hm'
  refine ⟨star c,?_⟩
  simpa only [conjTranspose_conjTranspose,conjTranspose_smul] using congrArg conjTranspose hc

def RectangularLines (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (E : I → Matrix n n ℂ) (t : Finset I),
    (∀ i, Projection (E i)) ∧ (∀ i, E i ≠ 0) ∧
    (∀ i j, i ≠ j → E i * E j = 0) ∧ (∑ i, E i) = 1 ∧
    (∀ i j A, F (E i * A * E j) = E i * F A * E j) ∧
    (∀ i A, E i * A = A → A * E i = A →
      ‖F A - (A.trace / (E i).trace) • E i‖ ≤ ρ^4 * ‖A‖) ∧
    (1-∑ i ∈ t, E i).trace.re ≤ 8*ρ^2 * Fintype.card n ∧
    (∀ i ∈ t, ∀ j ∈ t, ∀ (μ : ℝ) (V : Matrix n n ℂ),
      E i*V=V → V*E j=V → V ≠ 0 → F V=μ • V →
        |μ| ≤ ρ ∨ 1-ρ ≤ μ ∧ μ ≤ 1) ∧
    (∀ i j, HighLine F ρ (E i) (E j)) ∧
    ∀ i j, (E i).trace.re ≤ (E j).trace.re → PolarControl F ρ (E i) (E j)

theorem RectangularBlocks.lines (v : J → unitaryGroup n ℂ) (b : ℕ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/1024) (h : RectangularBlocks (lazyMatrix v ^ b) ρ) :
    RectangularLines (lazyMatrix v ^ b) ρ := by
  obtain ⟨I,hI,E,t,hp,hn,ho,hu,hb,hd,ht,hstrip,hpolar⟩ := h
  have hline (i j : I) (hij : (E i).trace.re ≤ (E j).trace.re) :
      HighLine (lazyMatrix v ^ b) ρ (E i) (E j) :=
    walk_high_line v b (hp i) (hp j) (zero_lt_one.trans_le ((hp j).tr_ge_one (hn j)))
      hij hρ hρ' (hd j) (hpolar i j hij)
  refine ⟨I,hI,E,t,hp,hn,ho,hu,hb,hd,ht,hstrip,fun i j => ?_,hpolar⟩
  rcases le_total (E i).trace.re (E j).trace.re with h|h
  · exact hline i j h
  · exact HighLine.flip (power_channel _ _) (hp j) (hp i) (hline j i h)

open Filter Center
open scoped Topology
variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ} {b : ℕ → ℕ}


theorem solved_lines [∀ i, Nonempty (X i)] {P₀ : Equations J}
    (h : Solves (U : Filter ℕ) u P₀) (hu : (U : Filter ℕ) ≤ atTop)
    (hT : RelativeT.Property (Presented P₀) ⊤) :
    ∃ (κ : ℝ) (b : ℕ → ℕ) (v : J × Bool → ∀ i, unitaryGroup (X i) ℂ) (ρ : ℕ → ℝ),
      0 < κ ∧ κ ≤ 1 ∧ Tendsto b (U : Filter ℕ) atTop ∧
      (∀ i, RankPartition (fun j => v j i) κ) ∧
      WalkEdits U u v ∧ WalkApprox U u v b ∧
      ScalarWalk U v b ∧ WalkIdempotent U v b ∧
      (∀ i, 0 < ρ i) ∧ (∀ i, ρ i ≤ 1/4) ∧ Tendsto ρ (U : Filter ℕ) (𝓝 0) ∧
      (∀ᶠ i in (U : Filter ℕ),
        RectangularLines (lazyMatrix (fun j => v j i) ^ b i) (ρ i)) ∧
      ∀ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ), (∀ i, starClosed (C i)) →
        (First (U : Filter ℕ) C u ↔ Rounds U v b C) := by
  obtain ⟨κ,b,v,r,hκ,hκ',hb,hp,he,ha,hs,hi,hr,hr',ht,hrect,hR⟩ :=
    solved_rectangles h hu hT
  refine ⟨κ,b,v,r,hκ,hκ',hb,hp,he,ha,hs,hi,hr,hr',ht,?_,hR⟩
  filter_upwards [hrect,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/1024)]
    with i hc hi'
  exact RectangularBlocks.lines _ _ (hr i) hi' hc

end LinearTest.Internal.Improvement
