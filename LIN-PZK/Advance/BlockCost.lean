import Advance.BlockMidpoint

/-! # Frobenius cost of replacing the compressed tuple by two unitaries -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


theorem norm_sub_sq_pair (X Y : Matrix n n ℂ) :
    ‖X-Y‖^2 = ‖X‖^2 + ‖Y‖^2 - 2*(Yᴴ*X).trace.re := by
  have h := pairing_symm X Y
  unfold pairing at h
  rw [HS.sq_trace,HS.sq_trace,HS.sq_trace,conjTranspose_sub,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,h]
  ring

theorem midpoint_edit_block (hp : Projection P) (w : unitaryGroup n ℂ)
    (v : Bool → unitaryGroup n ℂ)
    (he : P*((v false).val+(v true).val)=P*w.val*P+P*w.val*P) :
    (∑ b, ‖P*((v b).val-w.val)‖^2) = 2 * ‖w.val*P-P*w.val‖^2 := by
  have h := congrArg (fun X => ((P*w.val)ᴴ * X).trace.re) he
  dsimp only at h
  have hr : (P*w.val)ᴴ * (P*w.val*P)=(P*w.val)ᴴ * (w.val*P) := by
    rw [conjTranspose_mul,hp.herm,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc w.valᴴ P P,hp.square,Matrix.mul_assoc (w.valᴴ*P)]
  rw [Matrix.mul_add,Matrix.mul_add _ (P*w.val*P),hr,trace_add,Complex.add_re,
    Matrix.mul_add,trace_add,Complex.add_re] at h
  rw [Fintype.sum_bool,Matrix.mul_sub,Matrix.mul_sub,norm_sub_sq_pair,norm_sub_sq_pair,
    norm_sub_sq_pair,HS.left,HS.right,HS.right,HS.right]
  linarith only [h]

theorem midpoint_edit [DecidableEq I] {E : I → Matrix n n ℂ}
    (he : ∀ i, Projection (E i)) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hu : ∑ i, E i = 1) (w : unitaryGroup n ℂ) (v : Bool → unitaryGroup n ℂ)
    (hm : ∀ i, E i*((v false).val+(v true).val)=E i*w.val*E i+E i*w.val*E i) :
    (∑ b, ‖(v b).val-w.val‖^2) = 2 * (∑ i, ‖w.val*E i-E i*w.val‖^2) := by
  have hh (i) : block E i=E i := by rw [block,(he i).herm,(he i).square]
  have h : StackMaps E E := by
    refine ⟨fun i => ?_,fun i j hij => ?_,(sum_congr rfl fun i _ => hh i).trans hu⟩
    · rw [(he i).herm,(he i).square]
    · rw [(he j).herm,ho i j hij]
  calc
    _ = ∑ b, ∑ i, ‖E i*((v b).val-w.val)‖^2 := sum_congr rfl fun b _ => h.split_norm _
    _ = _ := by
      rw [sum_comm,Finset.mul_sum]
      exact sum_congr rfl fun i _ => midpoint_edit_block (he i) w v (hm i)

theorem midpoint_family [DecidableEq I] {E : I → Matrix n n ℂ}
    (he : ∀ i, Projection (E i)) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hu : ∑ i, E i = 1) (w : J → unitaryGroup n ℂ) :
    ∃ v : J × Bool → unitaryGroup n ℂ, (∀ j i, Commute (v j).val (E i)) ∧
      (∀ j i, E i*((v (j,false)).val+(v (j,true)).val)=
        E i*(w j).val*E i+E i*(w j).val*E i) ∧
      raw (fun j : J × Bool => w j.1) v 1 = ∑ i, boundary w (E i) := by
  choose v hv hm using fun j => simultaneous_midpoint he ho hu (w j)
  refine ⟨fun j => v j.1 j.2,fun j => hv _ _,hm,?_⟩
  simp only [boundary_raw,raw,Matrix.mul_one,Matrix.one_mul,Fintype.sum_prod_type,
    Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    fun j => midpoint_edit he ho hu (w j) (v j) (hm j),← Finset.sum_div,← Finset.mul_sum]
  rw [sum_comm]
  ring

end LinearTest.Internal.Improvement
