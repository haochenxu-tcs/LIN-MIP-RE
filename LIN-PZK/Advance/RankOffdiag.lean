import Advance.RankPinch
import Advance.RankStep

/-! Exactly the off-diagonal part of the reconstruction.
The prescribed map has scalar diagonal corners and the same off-diagonal
rectangles as the given walk. The equivalence is uniform on the operator unit ball. -/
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


def OffdiagReconstruction : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J]
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    (U : Ultrafilter ℕ) (_ : (U : Filter ℕ) ≤ atTop)
    (b : ℕ → ℕ) (_ : Tendsto b (U : Filter ℕ) atTop)
    (w : J → ∀ i, unitaryGroup (X i) ℂ)
    (I : ℕ → Type) [∀ i, Fintype (I i)]
    (E : ∀ i, I i → Matrix (X i) (X i) ℂ)
    (σ : ℕ → ℝ), (∀ i, 0 ≤ σ i) → Tendsto σ (U : Filter ℕ) (𝓝 0) →
    (∀ i, Corners (E i) (lazyMatrix (fun j => w j i) ^ b i) (σ i)) →
    WalkIdempotent U w b →
    ∃ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ),
      (∀ i, starClosed (C i)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ℕ), ∀ A : Matrix (X i) (X i) ℂ,
        OpBound A 1 → delta (matrixExpectation (C i) A)
          (rankOff (E i) (lazyMatrix (fun j => w j i) ^ b i) A) ≤ ε

omit [Nonempty J] in
theorem rank_off_iff {I : ℕ → Type} [∀ i, Fintype (I i)]
    {E : ∀ i, I i → Matrix (X i) (X i) ℂ} {σ : ℕ → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (ht : Tendsto σ (U : Filter ℕ) (𝓝 0))
    (h : ∀ i, Corners (E i) (lazyMatrix (fun j => u j i) ^ b i) (σ i))
    (C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)) :
    Rounds U u b C ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ℕ), ∀ A : Matrix (X i) (X i) ℂ,
        OpBound A 1 → delta (matrixExpectation (C i) A)
          (rankOff (E i) (lazyMatrix (fun j => u j i) ^ b i) A) ≤ ε := by
  constructor
  · intro hr ε hε
    filter_upwards [hr (ε/2) (by positivity),ht.eventually_le_const (half_pos hε)] with i hi he
    intro A hA
    have h' := ((h i).off_delta (hσ i) hA).trans he
    rw [rank_delta_symm] at h'
    exact (rank_delta_triangle _ _ _).trans
      ((add_le_add (hi A hA) h').trans_eq (add_halves ε))
  · intro hr ε hε
    filter_upwards [hr (ε/2) (by positivity),ht.eventually_le_const (half_pos hε)] with i hi he
    intro A hA
    exact (rank_delta_triangle _ _ _).trans ((add_le_add (hi A hA)
      (((h i).off_delta (hσ i) hA).trans he)).trans_eq (add_halves ε))

theorem offdiag_reconstruction : OffdiagReconstruction ↔ WalkReconstruction := by
  constructor
  · intro hrec J hJ hn X hX hd hnx U hu b hb w hs hi
    obtain ⟨σ,hσ,ht,hE⟩ := hs
    choose I hI E hx using hE
    have hcorn (i) : Corners (E i) (lazyMatrix (fun j => w j i) ^ b i) (σ i) := by
      obtain ⟨hp,hn,ho,hs,hb,hg⟩ := hx i
      exact ⟨hp,hn,ho,hs,hb,hg⟩
    obtain ⟨C,hC,hoff⟩ := hrec U hu b hb w I E σ hσ ht hcorn hi
    exact ⟨C,hC,(rank_off_iff hσ ht hcorn C).mpr hoff⟩
  · intro hrec J hJ hn X hX hd hnx U hu b hb w I hI E σ hσ ht hcorn hi
    have hs : ScalarWalk U w b := by
      refine ⟨σ,hσ,ht,fun i => ?_⟩
      obtain ⟨hp,hn,ho,hs,hb,hg⟩ := hcorn i
      exact ⟨I i,hI i,E i,hp,hn,ho,hs,hb,hg⟩
    obtain ⟨C,hC,hr⟩ := hrec U hu b hb w hs hi
    exact ⟨C,hC,(rank_off_iff hσ ht hcorn C).mp hr⟩

end LinearTest.Internal.Improvement
