import LinearTest.CenterEquivalence
import LinearTest.FrameWords

/-! # The first equality in P L.2 suffices for the matrix-to-point argument

The tracial commutant is expressed on uniformly operator-bounded sequences.
Coordinate approximation in Frame.Near has no operator bound. We prove the
reverse implication by replacing each fixed generator in the coordinate
commutant, which preserves the original bound of one.
-/

noncomputable section
namespace LinearTest.Internal
open Matrix Filter Center Frame
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {l : Filter ℕ} {J : Type}
    {C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)}
    {Γ : J → ∀ i, unitaryGroup (X i) ℂ}

def First (l : Filter ℕ) (C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ))
    (Γ : J → ∀ i, unitaryGroup (X i) ℂ) : Prop :=
  ∀ (R : ℝ) (V : ∀ i, Matrix (X i) (X i) ℂ), (∀ i, OpBound (V i) R) →
    (Represented l C V ↔ ∀ j,
      Tendsto (fun i => ‖V i * (Γ j i).val - (Γ j i).val * V i‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0))

theorem First.commutation (h : First l C Γ) (j : J) :
    CommutesWith l C (fun i => (Γ j i).val) := by
  intro R A ha hb
  apply (h R A hb).mp _ j
  exact ⟨R,A,ha,hb,by simp only [sub_self,norm_zero,zero_div]; exact tendsto_const_nhds⟩

theorem near_commutes {V : ∀ i, unitaryGroup (X i) ℂ}
    (hs : ∀ i, ∀ B ∈ C i, Bᴴ ∈ C i) (h : CommutesWith l C (fun i => (V i).val))
    {W : ∀ i, unitaryGroup (X i) ℂ} (hw : Near l C (fun i => (W i).val)) :
    AsymComm l W V := by
  obtain ⟨A,ha,ht⟩ := hw
  obtain ⟨D,hd,_,hb,he⟩ := commutant_lift_bound C hs (fun i => (V i).val) h.unitaries
  have hh := (he.const_mul 2).add (ht.const_mul 2)
  rw [mul_zero,zero_add] at hh
  refine squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) hh
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hm := (hb i 1 (unitary_bound _)).commutator (hd i _ (ha i)).symm (W i).val
  rw [mul_one, norm_sub_rev (D i * _)] at hm
  change ‖(W i).val * (V i).val - (V i).val * (W i).val‖ ≤ _
  have h₁ := norm_sub_le_norm_sub_add_norm_sub ((W i).val * (V i).val)
    ((W i).val * D i) ((V i).val * (W i).val)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub ((W i).val * D i)
    (D i * (W i).val) ((V i).val * (W i).val)
  rw [← Matrix.mul_sub, HS.left] at h₁
  rw [← Matrix.sub_mul, HS.right, norm_sub_rev (D i) (V i).val] at h₂
  linarith only [h₁,h₂,hm]

theorem First.represents (h : First l C Γ) (hs : ∀ i, ∀ B ∈ C i, Bᴴ ∈ C i) :
    Represents l C Γ := by
  intro S
  refine ⟨fun hm j => near_commutes hs (h.commutation j) hm, ?_⟩
  intro hc
  obtain ⟨_,V,hV,_,ht⟩ := (h 1 (fun i => (S i).val) (fun i => unitary_bound _)).mpr hc
  exact ⟨V,hV,ht⟩

/-- The three sequence-level outputs needed from L.2, with the tests in
the last two equalities performed on all bounded asymptotic commutants.
-/
theorem First.lifts (h : First l C Γ) (hs : ∀ i, ∀ B ∈ C i, Bᴴ ∈ C i)
    {R : ℝ} {V : ∀ i, Matrix (X i) (X i) ℂ} (hv : ∀ i, OpBound (V i) R) :
    let comm := fun (A : ∀ i, Matrix (X i) (X i) ℂ) => ∀ j,
      Tendsto (fun i => ‖A i * (Γ j i).val - (Γ j i).val * A i‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)
    let doubleComm := ∀ (B : ℝ) (A : ∀ i, Matrix (X i) (X i) ℂ),
      (∀ i, OpBound (A i) B) → comm A →
      Tendsto (fun i => ‖A i * V i - V i * A i‖ /
        Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)
    (Represented l (fun i => Subalgebra.centralizer ℂ (C i : Set (Matrix (X i) (X i) ℂ)))
      V ↔ doubleComm) ∧ (Represented l (fun i => Center.center (C i)) V ↔
        comm V ∧ doubleComm) := by
  intro comm doubleComm
  have hd : CommutesWith l C V ↔ doubleComm := by
    refine ⟨fun hc B A ho ha => (commutesWith_represented_iff hv).mp hc A
      ((h B A ho).mpr ha),fun hc B A ha ho => hc B A ho ((h B A ho).mp ?_)⟩
    exact ⟨B,A,ha,ho,by simp only [sub_self,norm_zero,zero_div]; exact tendsto_const_nhds⟩
  exact ⟨(commutant_iff hs hv).trans hd,
    (center_iff hs).trans (and_congr (h R V hv) hd)⟩

end LinearTest.Internal
