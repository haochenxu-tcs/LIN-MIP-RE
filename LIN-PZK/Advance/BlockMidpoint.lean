import Advance.BlockDilation

/-! # Exact midpoint identities on a reducing partition -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


variable {m : Type} [Fintype m] [DecidableEq m] {A : Matrix n m ℂ}

theorem frame_contraction (ha : Aᴴ*A=1) (u : unitaryGroup n ℂ) :
    (1-(Aᴴ*u.val*A)ᴴ*(Aᴴ*u.val*A)).PosSemidef := by
  have hp : Projection (Aᴴ*A) := by rw [ha];exact Projection.one
  have hq := ((range_proj hp).sub Projection.one (Matrix.mul_one _)).pos
  have h := hq.conjTranspose_mul_mul_same (u.val*A)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc u.valᴴ,show u.valᴴ*u.val=1 from u.property.1,
    Matrix.one_mul,ha] at h
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

theorem frame_lift (ha : Aᴴ*A=1) (u : unitaryGroup m ℂ) :
    let V := A*u.val*Aᴴ
    Vᴴ*V=A*Aᴴ ∧ A*Aᴴ*V=V ∧ V*(A*Aᴴ)=V := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul,← Matrix.mul_assoc u.valᴴ,
      show u.valᴴ*u.val=1 from u.property.1,Matrix.one_mul]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc A Aᴴ A,ha,Matrix.mul_one]
  · rw [Matrix.mul_assoc (A*u.val),← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul]

theorem corner_midpoint (hp : Projection P) (u : unitaryGroup n ℂ) :
    ∃ V : Bool → Matrix n n ℂ,
      (∀ b, (V b)ᴴ*V b=P) ∧ (∀ b, P*V b=V b) ∧ (∀ b, V b*P=V b) ∧
      V false+V true = P*u.val*P + P*u.val*P := by
  obtain ⟨W,S,ht⟩ := projection_spectrum hp
  let A := columns W S
  have ha : Aᴴ*A=1 := columns_initial _ _
  have he : P=A*Aᴴ := ht.trans (columns_final W S).symm
  obtain ⟨U,V,h⟩ := two_unitaries (frame_contraction ha u)
  let F := fun b : Bool => if b then V else U
  refine ⟨fun b => A*(F b).val*Aᴴ,fun b => (frame_lift ha (F b)).1.trans he.symm,
    fun b => ?_,fun b => ?_,?_⟩
  · rw [he]; exact (frame_lift ha (F b)).2.1
  · rw [he]; exact (frame_lift ha (F b)).2.2
  · change A*U.val*Aᴴ + A*V.val*Aᴴ = _
    rw [← Matrix.add_mul,← Matrix.mul_add,h,Matrix.mul_add,Matrix.add_mul,he]
    simp only [Matrix.mul_assoc]

theorem simultaneous_midpoint [DecidableEq I] {E : I → Matrix n n ℂ}
    (he : ∀ i, Projection (E i)) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hu : ∑ i, E i = 1) (w : unitaryGroup n ℂ) :
    ∃ v : Bool → unitaryGroup n ℂ, (∀ b i, Commute (v b).val (E i)) ∧
      ∀ i, E i*((v false).val+(v true).val)=E i*w.val*E i+E i*w.val*E i := by
  choose V hv hL hR hmid using fun i => corner_midpoint (he i) w
  have hh (i) : block E i=E i := by rw [block,(he i).herm,(he i).square]
  have h : StackMaps E E := by
    refine ⟨fun i => ?_,fun i j hij => ?_,(sum_congr rfl fun i _ => hh i).trans hu⟩
    · rw [(he i).herm,(he i).square]
    · rw [(he j).herm,ho i j hij]
  choose v h1 h2 using fun b =>
    h.stack_unitary he (fun i => V i b) (fun i => hv i b) (fun i => hL i b)
  refine ⟨v,fun b i => (hh i) ▸ h2 b i,fun i => ?_⟩
  rw [Matrix.mul_add,h1,h1,hR,hR,hmid]

end LinearTest.Internal.Improvement
