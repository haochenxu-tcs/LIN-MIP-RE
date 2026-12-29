import Advance.BlockFrame
import LinearTest.MatrixCheeger
import LinearTest.CheegerDouble

/-! # Cheeger inequality in an arbitrary corner of an ambient matrix algebra

The coefficient b is for boundary, i.e. a quarter of the averaged
commutator square. The symmetric channel doubles it; its Poincaré
bound is divided by two at the end.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


theorem energy_twice (u : J → unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    Cheeger.energy (doubled u) X = 2 * boundary u X := by
  rw [doubled_energy,boundary_raw,raw,Fintype.expect_eq_sum_div_card]
  ring

theorem full_gap (u : J → unitaryGroup n ℂ) {b : ℝ} (hb : 0 < b)
    (hc : ∀ X, Projection X → 2*X.rank ≤ Fintype.card n →
      b * X.trace.re ≤ boundary u X) (X : Matrix n n ℂ) :
    b^2 * ‖X - (X.trace / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)‖^2 ≤
      boundary u X := by
  cases isEmpty_or_nonempty n with
  | inl h =>
    have h0 : X = 0 := Subsingleton.elim _ _
    rw [h0]
    simp [boundary_raw,raw]
  | inr h =>
    have hcut (q : Matrix n n ℂ) (hq : q.IsHermitian) (hq' : q*q=q)
        (hr : 2*q.rank ≤ Fintype.card n) :
        2*b*q.rank ≤ ((1-q)*doubled u q).trace.re := by
      have hp : Projection q := ⟨hq.eq,hq'⟩
      have he : ((1-q)*doubled u q).trace.re = Cheeger.energy (doubled u) q := by
        rw [Cheeger.energy,hp.herm,Matrix.mul_sub,hp.square,Matrix.sub_mul,
          Matrix.one_mul,trace_sub,trace_sub,(doubled_channel u).trace]
      rw [he,energy_twice,← hp.trace_rank,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc q hp hr) (by norm_num)
    have h := Cheeger.matrix (doubled_channel u) (show 0 < 2*b by positivity) hcut X
    change _ ≤ Cheeger.energy (doubled u) X at h
    rw [energy_twice] at h
    linarith only [h]

theorem ambient_gap (v : J → unitaryGroup n ℂ) {b : ℝ} (hb : 0 < b)
    (hp : Projection P) (hv : ∀ j, Commute (v j).val P)
    (hc : ∀ X, Projection X → P*X=X → 2*X.rank ≤ P.rank →
      b * X.trace.re ≤ boundary v X)
    (X : Matrix n n ℂ) (hl : P*X=X) (hr : X*P=X) :
    b^2 * ‖X - (X.trace / P.trace) • P‖^2 ≤ boundary v X := by
  obtain ⟨W,S,ht⟩ := projection_spectrum hp
  let A := columns W S
  have ha : Aᴴ*A=1 := columns_initial W S
  have he : P=A*Aᴴ := ht.trans (columns_final W S).symm
  have hk : P.rank = Fintype.card S := by rw [ht,cut_rank,Fintype.card_coe]
  obtain ⟨u,hu⟩ := frame_boundary ha v (by rw [← he];exact hv)
  have hcut (Y : Matrix S S ℂ) (hy : Projection Y) (hy' : 2*Y.rank ≤ Fintype.card S) :
      b * Y.trace.re ≤ boundary u Y := by
    obtain ⟨hz,hi,hrk⟩ := frame_projection ha hy
    have hd := hc _ hz (by rw [he];exact hi) (by rwa [hrk,hk])
    rwa [hu,frame_trace ha] at hd
  let Z := Aᴴ*X*A
  have hx : A*Z*Aᴴ = X := by
    unfold Z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← he,hl,Matrix.mul_assoc,← he,hr]
  have htr : Z.trace = X.trace := (frame_trace ha Z).symm.trans (congrArg trace hx)
  have ht' : P.trace = (Fintype.card S : ℂ) := by
    rw [he,trace_mul_comm,ha,trace_one]
  have h := full_gap u hb hcut Z
  rw [← hu,hx,← frame_norm ha,htr,← ht',Matrix.mul_sub,Matrix.sub_mul,
    hx,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← he] at h
  exact h

end LinearTest.Internal.Improvement
