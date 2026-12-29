import LinearTest.CenterLift

/-!
# Sequence criteria for the relative commutant and center (P L.2)

Representatives carry an operator bound independent of the coordinate.
Equality of representatives means vanishing normalized Hilbert–Schmidt
distance. The tests may use every bounded sequence in the subalgebras,
without assuming those sequences unitary.
-/
noncomputable section
namespace LinearTest.Center
open Matrix Filter Adjoint
open scoped Matrix Topology InnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

section Finite
variable {X : Type} [Fintype X] [DecidableEq X]
    {A : Matrix X X ℂ} {R : ℝ}

omit [DecidableEq X] in
private theorem vec_inner (B D : Matrix X X ℂ) :
    ⟪vec B, vec D⟫_ℂ = (Bᴴ * D).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type,Finset.sum_comm]
  simp only [trace,diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, RCLike.inner_apply, mul_comm]
  rfl

omit [DecidableEq X] in
theorem OpBound.adjoint (h : OpBound A R) : OpBound Aᴴ R := by
  intro Y
  have hp := re_inner_le_norm (𝕜 := ℂ) (vec Y) (vec (A * (Aᴴ * Y)))
  rw [vec_inner,norm_vec,norm_vec] at hp
  have hb : ‖Aᴴ * Y‖^2 ≤ ‖Y‖ * (R * ‖Aᴴ * Y‖) := by
    rw [HS.sq_trace,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    exact hp.trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  by_cases hz : ‖Aᴴ * Y‖ = 0
  · rw [hz]
    exact (norm_nonneg _).trans (h _)
  apply (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
  linarith only [hb]

omit [DecidableEq X] in
theorem OpBound.right (h : OpBound A R) (Y : Matrix X X ℂ) : ‖Y * A‖ ≤ R * ‖Y‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose,conjTranspose_mul]
  exact (h.adjoint Yᴴ).trans_eq (by rw [Matrix.frobenius_norm_conjTranspose])

omit [DecidableEq X] in
theorem OpBound.commutator (h : OpBound A R) {W : Matrix X X ℂ}
    (hw : Commute W A) (V : Matrix X X ℂ) :
    ‖A * V - V * A‖ ≤ 2 * R * ‖V-W‖ := by
  have he : A * V - V * A = A * (V-W) - (V-W) * A := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hw.eq,sub_sub_sub_cancel_right]
  rw [he,two_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _) (h.right _))

end Finite

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (l : Filter ℕ) (C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ))
    (V : ∀ i, Matrix (X i) (X i) ℂ)

def Represented : Prop :=
  ∃ (R : ℝ) (W : ∀ i, Matrix (X i) (X i) ℂ), (∀ i, W i ∈ C i) ∧
    (∀ i, OpBound (W i) R) ∧
    Tendsto (fun i => ‖V i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)

def CommutesWith : Prop :=
  ∀ (R : ℝ) (A : ∀ i, Matrix (X i) (X i) ℂ), (∀ i, A i ∈ C i) →
    (∀ i, OpBound (A i) R) →
    Tendsto (fun i => ‖A i * V i - V i * A i‖ /
      Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)

variable {l C V}

theorem CommutesWith.unitaries (h : CommutesWith l C V)
    (U : ∀ i, unitaryGroup (X i) ℂ) (hu : ∀ i, (U i).val ∈ C i) :
    Tendsto (fun i => ‖(U i).val * V i - V i * (U i).val‖ /
      Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0) :=
  h 1 (fun i => (U i).val) hu (fun i => unitary_bound (U i))

theorem commutesWith_of_approx {W : ∀ i, Matrix (X i) (X i) ℂ}
    (hw : ∀ i, ∀ A ∈ C i, Commute (W i) A)
    (ht : Tendsto (fun i => ‖V i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)) :
    CommutesWith l C V := by
  intro R A ha ho
  have he := ht.const_mul (2 * R)
  rw [mul_zero] at he
  refine squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ he
  intro i
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((ho i).commutator (hw i _ (ha i)) _) (Real.sqrt_nonneg _)

theorem commutant_iff (hstar : ∀ i, ∀ B ∈ C i, Bᴴ ∈ C i)
    {R : ℝ} (hv : ∀ i, OpBound (V i) R) :
    Represented l (fun i => Subalgebra.centralizer ℂ (C i : Set (Matrix (X i) (X i) ℂ))) V ↔
      CommutesWith l C V := by
  constructor
  · rintro ⟨_,W,hw,_,ht⟩
    exact commutesWith_of_approx
      (fun i B hb => (hw i B hb).symm) ht
  · intro h
    obtain ⟨W,hw,_,ho,ht⟩ := commutant_lift_bound C hstar V h.unitaries
    exact ⟨R,W,fun i =>
      (fun B hb => (hw i B hb).eq.symm),fun i => ho i R (hv i),ht⟩

theorem center_iff (hstar : ∀ i, ∀ B ∈ C i, Bᴴ ∈ C i) :
    Represented l (fun i => center (C i)) V ↔ Represented l C V ∧ CommutesWith l C V := by
  constructor
  · rintro ⟨R,W,hw,ho,ht⟩
    exact ⟨⟨R,W,fun i => (mem_center.mp (hw i)).1,ho,ht⟩,
      commutesWith_of_approx (fun i => (mem_center.mp (hw i)).2) ht⟩
  · rintro ⟨⟨R,hr⟩,hc⟩
    exact ⟨R,center_lift_bound C hstar V R hr hc.unitaries⟩

/-- The commutation test is insensitive to changing from coordinate
representatives to any sequences equal to them in normalized 2-norm. -/
theorem commutesWith_represented_iff {R : ℝ} (hv : ∀ i, OpBound (V i) R) :
    CommutesWith l C V ↔
      ∀ A : ∀ i, Matrix (X i) (X i) ℂ, Represented l C A →
        Tendsto (fun i => ‖A i * V i - V i * A i‖ /
          Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0) := by
  constructor
  · rintro h A ⟨S,B,hb,ho,ht⟩
    have hu := (h S B hb ho).add (ht.const_mul (2*R))
    rw [mul_zero,add_zero] at hu
    refine squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ hu
    intro i
    rw [← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have he : A i * V i - V i * A i =
        B i * V i - V i * B i + ((A i - B i) * V i - V i * (A i - B i)) := by
      rw [Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [he,two_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_sub_le _ _).trans (add_le_add ((hv i).right _) (hv i _))))
  · intro h S A ha ho
    exact h A ⟨S,A,ha,ho,by simp only [sub_self,norm_zero,zero_div]; exact tendsto_const_nhds⟩

end LinearTest.Center
