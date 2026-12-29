import Advance.BlockMidpoint

/-! # Transfer of cut bounds between an ambient corner and a matrix algebra -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


variable {m : Type} [Fintype m] [DecidableEq m] {A : Matrix n m ℂ}

theorem frame_trace (ha : Aᴴ*A=1) (X : Matrix m m ℂ) :
    (A*X*Aᴴ).trace=X.trace := by
  rw [trace_mul_comm,← Matrix.mul_assoc,ha,Matrix.one_mul]

theorem frame_norm (ha : Aᴴ*A=1) (X : Matrix m m ℂ) :
    ‖A*X*Aᴴ‖^2=‖X‖^2 := by
  rw [HS.sq_trace,HS.sq_trace,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul,← Matrix.mul_assoc Xᴴ X,
    ← Matrix.mul_assoc A _ Aᴴ,frame_trace ha]

theorem frame_projection (ha : Aᴴ*A=1) {X : Matrix m m ℂ} (hx : Projection X) :
    Projection (A*X*Aᴴ) ∧ (A*Aᴴ)*(A*X*Aᴴ) = A*X*Aᴴ ∧
    (A*X*Aᴴ).rank=X.rank := by
  have hp : Projection (A*X*Aᴴ) := by
    refine ⟨by rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hx.herm,Matrix.mul_assoc],?_⟩
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul,← Matrix.mul_assoc X X,hx.square]
  refine ⟨hp,?_,?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul]
  · apply Nat.cast_injective (R:=ℝ)
    rw [← hp.trace_rank,← hx.trace_rank,frame_trace ha]

theorem frame_unitary (ha : Aᴴ*A=1) (v : unitaryGroup n ℂ)
    (h : Commute v.val (A*Aᴴ)) :
    ∃ u : unitaryGroup m ℂ, v.val*A=A*u.val ∧ Aᴴ*v.val=u.val*Aᴴ := by
  have hl : v.val*A=A*(Aᴴ*v.val*A) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← h.eq,Matrix.mul_assoc,Matrix.mul_assoc A Aᴴ,
      ha,Matrix.mul_one]
  have hr : Aᴴ*v.val=Aᴴ*v.val*A*Aᴴ := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc Aᴴ v.val,h.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ha,Matrix.one_mul]
  have hu : Aᴴ*v.val*A ∈ unitaryGroup m ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    change (Aᴴ*v.val*A)ᴴ*(Aᴴ*v.val*A)=1
    have hh : (v.val*A)ᴴ * (v.val*A) = 1 := by
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc v.valᴴ,
        show v.valᴴ*v.val=1 from v.property.1,Matrix.one_mul,ha]
    rw [hl,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul] at hh
    exact hh
  exact ⟨⟨_,hu⟩,hl,hr⟩

theorem frame_boundary (ha : Aᴴ*A=1) (v : J → unitaryGroup n ℂ)
    (h : ∀ j, Commute (v j).val (A*Aᴴ)) :
    ∃ u : J → unitaryGroup m ℂ, ∀ X : Matrix m m ℂ,
      boundary v (A*X*Aᴴ) = boundary u X := by
  choose u hl hr using fun j => frame_unitary ha (v j) (h j)
  refine ⟨u,fun X => ?_⟩
  rw [boundary_raw,boundary_raw,raw,raw]
  congr 2
  apply sum_congr rfl
  intro j _
  have he : (v j).val*(A*X*Aᴴ)-(A*X*Aᴴ)*(v j).val =
      A*((u j).val*X-X*(u j).val)*Aᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.mul_assoc (A*X) Aᴴ,hr]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  rw [he,frame_norm ha]

end LinearTest.Internal.Improvement
