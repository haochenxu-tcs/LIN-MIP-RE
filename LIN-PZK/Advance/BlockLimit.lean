import Advance.BlockRectangular

/-! # A vanishing spectral strip on the slow powers of the same edited tuple -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


open Filter Center
open scoped Topology
variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ} {b : ℕ → ℕ}

theorem rectangular_walk [∀ i, Nonempty (X i)] (hu : (U : Filter ℕ) ≤ atTop)
    (h : ScalarWalk U u b) (hi : WalkIdempotent U u b) :
    ∃ ρ : ℕ → ℝ, (∀ i, 0 < ρ i) ∧ (∀ i, ρ i ≤ 1/4) ∧
      Tendsto ρ (U : Filter ℕ) (𝓝 0) ∧
      ∀ᶠ i in (U : Filter ℕ),
        RectangularBlocks (lazyMatrix (fun j => u j i) ^ b i) (ρ i) := by
  classical
  obtain ⟨σ,_,ht,hs⟩ := h
  let r := fun m : ℕ => (1 / ((m:ℝ)+1)) / 4
  have hr (m) : 0 < r m := by unfold r;positivity
  have hr' (m) : r m ≤ 1/4 := by
    unfold r
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    simp
  let Q (i m : ℕ) := RectangularBlocks (lazyMatrix (fun j => u j i) ^ b i) (r m)
  have hq (m) : ∀ᶠ i in (U : Filter ℕ), Q i m := by
    have hpos := pow_pos (hr m) 4
    filter_upwards [ht.eventually_le_const hpos,hi _ hpos] with i hσ hX
    exact scalar_rectangles (hs i) (power_channel _ _) (rank_walk_schwarz _ _)
      (hr m) (hr' m) hσ hX
  let a (i : ℕ) := Nat.findGreatest (Q i) i
  have he (m : ℕ) : ∀ᶠ i in (U : Filter ℕ), Q i (a i) ∧ m ≤ a i := by
    filter_upwards [hq m,hu (eventually_ge_atTop m)] with i hQ hm
    exact ⟨Nat.findGreatest_spec hm hQ,Nat.le_findGreatest (P:=Q i) hm hQ⟩
  have ha : Tendsto a (U : Filter ℕ) atTop :=
    tendsto_atTop.mpr fun m => (he m).mono fun _ h => h.2
  have hl : Tendsto r atTop (𝓝 0) := by
    simpa only [r,zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (4:ℝ))
  exact ⟨r ∘ a,fun _ => hr _,fun _ => hr' _,hl.comp ha,(he 0).mono fun _ h => h.1⟩

/-- ALT through (5.6) from the original presented-group hypotheses. The
remaining approximation is by concrete finite star subalgebras. -/
theorem solved_rectangles [∀ i, Nonempty (X i)] {P₀ : Equations J}
    (h : Solves (U : Filter ℕ) u P₀) (hu : (U : Filter ℕ) ≤ atTop)
    (hT : RelativeT.Property (Presented P₀) ⊤) :
    ∃ (κ : ℝ) (b : ℕ → ℕ) (v : J × Bool → ∀ i, unitaryGroup (X i) ℂ) (ρ : ℕ → ℝ),
      0 < κ ∧ κ ≤ 1 ∧ Tendsto b (U : Filter ℕ) atTop ∧
      (∀ i, RankPartition (fun j => v j i) κ) ∧
      WalkEdits U u v ∧ WalkApprox U u v b ∧
      ScalarWalk U v b ∧ WalkIdempotent U v b ∧
      (∀ i, 0 < ρ i) ∧ (∀ i, ρ i ≤ 1/4) ∧ Tendsto ρ (U : Filter ℕ) (𝓝 0) ∧
      (∀ᶠ i in (U : Filter ℕ),
        RectangularBlocks (lazyMatrix (fun j => v j i) ^ b i) (ρ i)) ∧
      ∀ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ), (∀ i, starClosed (C i)) →
        (First (U : Filter ℕ) C u ↔ Rounds U v b C) := by
  obtain ⟨κ,b,v,hκ,hκ',hb,hp,he,ha,hs,hi,hR⟩ := rank_solved h hu hT
  obtain ⟨ρ,hr,hr',ht,hrect⟩ := rectangular_walk hu hs hi
  exact ⟨κ,b,v,ρ,hκ,hκ',hb,hp,he,ha,hs,hi,hr,hr',ht,hrect,hR⟩

end LinearTest.Internal.Improvement
