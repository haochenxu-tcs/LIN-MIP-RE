import LinearTest.FrameWords
import LinearTest.CenterLift

/-!
# From a realized relative commutant to structural generators on a common frame

The input Represents is the unitary-sequence characterization of C.
The hypotheses on the normalizers are fixed ordinary words in the
generators, with residual vanishing along the filter.
-/
noncomputable section
namespace LinearTest.Frame
open Matrix Filter Atom
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {l : Filter ℕ} {J : Type}
    {C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)}
    {Γ : J → ∀ i, unitaryGroup (X i) ℂ}
    {V : ∀ i, unitaryGroup (X i) ℂ}

theorem Represents.central (h : Represents l C Γ)
    (hstar : ∀ i M, M ∈ C i → Mᴴ ∈ C i)
    (j : J) (hj : ∀ k, AsymComm l (Γ j) (Γ k)) :
    Near l (fun i => Center.center (C i)) (fun i => (Γ j i).val) := by
  apply Center.center_lift C hstar (fun i => (Γ j i).val) ((h _).mpr hj)
  intro U hu
  exact (h U).mp (exact_near l hu) j

theorem Represents.normalizes (h : Represents l C Γ)
    (hstar : ∀ i M, M ∈ C i → Mᴴ ∈ C i)
    (hv : Conjugates l Γ V) (hi : Conjugates l Γ (fun i => (V i)⁻¹)) :
    Normalizes l (fun i => Center.center (C i)) V := by
  intro S hs _
  have hh := h.conjugated hv (S := S) (fun i => (Center.mem_center.mp (hs i)).1)
  apply Center.center_lift C hstar _ hh
  intro U hu
  have ht : Near l C (fun i => ((V i)⁻¹ * U i * V i).val) := by
    simpa only [inv_inv] using h.conjugated hi (S := U) hu
  have hm : AsymComm l S (fun i => (V i)⁻¹ * U i * V i) :=
    Near.commutes_center (W := fun i => (V i)⁻¹ * U i * V i) ht hs
  exact (AsymComm.conjugate (V := V) (W := U) hm).symm

theorem Represents.coordinates (h : Represents l C Γ)
    (hstar : ∀ i M, M ∈ C i → Mᴴ ∈ C i) :
    ∃ (A : ℕ → Type) (_ : ∀ i, Fintype (A i)) (_ : ∀ i, DecidableEq (A i))
      (r : ∀ i, A i → ℕ) (e : ∀ i, X i ≃ Pt (r i)) (W : ∀ i, U (r i)),
      (∀ i a, 0 < r i a) ∧
      (∀ V, Conjugates l Γ V → Conjugates l Γ (fun i => (V i)⁻¹) →
        NormalizesSigns l (fun i => map (e i) (W i) (V i))) ∧
      ∀ (j : J) (p : ℕ) [NeZero p], (∀ k, AsymComm l (Γ j) (Γ k)) →
        Tendsto (fun i => HS.dist₂ (Γ j i ^ p) 1) l (𝓝 0) →
        ∃ f : ∀ i, A i → ZMod p,
          Tendsto (fun i => HS.dist₂ (map (e i) (W i) (Γ j i))
            (phase (fun x : Pt (r i) => f i x.1))) l (𝓝 0) := by
  obtain ⟨A,ft,de,r,e,W,hr,_,hn,hp⟩ := transfer (fun i => Center.center (C i))
    (fun i => Center.center_star (C i) (hstar i)) (fun i => Center.center_comm (C i))
  exact ⟨A,ft,de,r,e,W,hr,
    fun _ hv hi => hn l _ (h.normalizes hstar hv hi),
    fun j p _ hj ht => hp l (Γ j) p (h.central hstar j hj) ht⟩

end LinearTest.Frame
